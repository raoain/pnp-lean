"""回归：核对试题、边界和反解与正算的一致性。"""
import json
from pathlib import Path
from fractions import Fraction as Q
from runpy import run_path
step = run_path(str(Path(__file__).with_name('step.py')))['step']

rows = json.loads(Path(__file__).with_name("试题.json").read_text(encoding="utf8"))
keys = [("作用", -5), ("缺项", "输运"), ("外部进项", 10), ("剩余时间", 3),
        ("缺项", "损耗"), ("新增损伤上限", 3), ("新增损伤上限", 2),
        ("新增损伤上限", Q(3,2)), ("判定", "无可行非负新增损伤")]
assert len(rows) == len(keys)
for row, (key, value) in zip(rows, keys):
    result = step(row["前态"], row["输入"])
    assert result[key] == value, (row, result)
print("9 道试题逐项通过")

count = 0
for old in range(9):
    for eta in [0, Q(1,2), 1]:
        for income in [6, 7, 8, 10]:
            for elapsed in [0, 3, 4, 5]:
                pre = dict(储备=0, 损伤=old)
                trial = dict(实测进项=income, 维持=6, 损耗=1, 参考期=4, 耗时=elapsed, 已消去比例=eta)
                reverse = step(pre, dict(trial, 求="新增损伤上限"))
                bound = reverse.get("新增损伤上限")
                assert (bound is not None) == (income > 7 and elapsed < 4 and income-7 >= old*(1-eta))
                for delta in [Q(k,2) for k in range(9)]:
                    forward = step(pre, dict(trial, 求="余量", 新增损伤=delta))
                    assert (forward["Λ"] > 0) == (bound is not None and delta <= bound)
                    count += 1
print(count, "组正算与反解一致")

# 同单位的不同来源不自动代换。只求作用时不要求它属于输运。
channel = dict(求="进项", 结构量=5, 系数=2, G值=1, 作用单位="J/拍",
               串联效率=1, ε=1, 处理上限=12, 供给=15)
cap = dict(channel, 作用角色="输运上限")
assert step({}, channel)["缺项"] == "作用角色"
assert step({}, dict(channel, 作用角色="损耗"))["缺项"] == "输运"
assert step({}, cap)["外部进项"] == 10
assert step({}, dict(cap, 作用单位="N"))["缺项"] == "输运"
assert step({}, dict(cap, G值=-1))["缺项"] == "带符号通量的入向约定"
assert step({}, dict(channel, 求="作用"))["作用"] == 10
assert step({}, dict(channel, 输运=7))["外部进项"] == 7
assert step({}, dict(channel, 实测进项=8))["外部进项"] == 8
print("8 项作用、输运和实测来源检查通过")

# 符号表第四节的合成例。固定平均功率，改变结算窗，体积速率不变。
for dt in (30, 60, 120):
    volume, power, per_mol = Q(1, 2), Q(2), Q(20)
    cost = power * dt
    q_energy = cost / (volume * dt)
    q_vol = q_energy / per_mol
    assert q_energy == 4 and q_vol == Q(1, 5)
    assert q_vol * volume * dt * per_mol == cost
print("3 个时间窗的能量与物质量换算通过")
