param([string]$Python = '',[switch]$CoreOnly)
$ErrorActionPreference = 'Stop'
$previousPath = $env:LEAN_PATH
$build = Join-Path ([IO.Path]::GetTempPath()) ('tree-proof-' + [guid]::NewGuid().ToString('N'))
$version = '+leanprover/lean4:v4.36.0'
$modules = 'AIOrigin','Maintenance','BranchTree','History','Questions','Cooperation','Division','Lineage','Course','Inheritance','Pedigree','CommonTree','Era','Origin','OriginBoundary','Retrace','Revision'
Push-Location -LiteralPath $PSScriptRoot
try {
    New-Item -ItemType Directory -Path $build | Out-Null
    $env:LEAN_PATH = $build
    foreach ($module in $modules) {
        Write-Output "核对 $module.lean"
        $opts = @($version,'-DwarningAsError=true')
        $opts += @('-o',(Join-Path $build "$module.olean"))
        & lean @opts "$module.lean"
        if ($LASTEXITCODE -ne 0) { throw "核对失败 $module" }
    }
    if (!$CoreOnly) {
        foreach ($script in 'check.mjs','verify-history.mjs','verify-division.mjs') {
            & node $script
            if ($LASTEXITCODE -ne 0) { throw "核对失败 $script" }
        }
        if (!$Python) { $Python = if (Get-Command python3 -ErrorAction SilentlyContinue) { 'python3' } else { 'python' } }
        foreach ($test in '../examples/maintenance/verify.py','verify-lineage.py') {
            & $Python -X utf8 -B $test
            if ($LASTEXITCODE -ne 0) { throw "核对失败 $test" }
        }
    }
    $reportArgs = @("report.mjs")
    if ($CoreOnly) { $reportArgs += "--core" }
    & node @reportArgs
    if ($LASTEXITCODE -ne 0) { throw "生成摘要失败" }
} finally {
    $env:LEAN_PATH = $previousPath
    Pop-Location
    foreach ($module in $modules) {
        $lib = Join-Path $build "$module.olean"
        if (Test-Path -LiteralPath $lib -PathType Leaf) { Remove-Item -LiteralPath $lib }
    }
    if ((Test-Path -LiteralPath $build) -and !(Get-ChildItem -LiteralPath $build -Force)) {
        Remove-Item -LiteralPath $build
    }
}
