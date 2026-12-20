"""维护分支的演算示例。所有能量统一为每拍，输入不用对象名称或档位。"""
from fractions import Fraction as Q


def transfer(x):
    """沿用原传递核。只接受已给出的通道响应，不猜 G 的函数形状。"""
    for k in ("结构量", "系数", "G值", "作用单位"):
        if x.get(k) is None or x.get(k) == "":
            raise KeyError(k)
    return Q(str(x["结构量"])) * Q(str(x["系数"])) * Q(str(x["G值"]))


def step(previous, inputs):
    """返回本次诊断和独立的后继记录。缺项或终止时不提交新的原线状态。"""
    if previous is None:
        raise ValueError("没有可继承的状态")
    x = dict(inputs)
    goal = x.get("求", "自维")
    out = {"下一拍": None, "R": None, "Λ": None}

    def result(reason, **details):
        return {**out, "判定": reason, **details}

    def num(key, data=None):
        value = (x if data is None else data)[key]
        if value is None:
            raise KeyError(key)
        n = Q(str(value))
        if n < 0:
            raise ValueError(key + " 不得为负")
        return n

    try:
        if goal == "作用":
            return result("已求作用", 作用=transfer(x), 单位=x["作用单位"])
        if goal == "侵蚀时间":
            rate = num("侵蚀速率")
            if rate == 0:
                return result("恒定零速率下无有限侵蚀时间")
            return result("已求侵蚀时间", 剩余时间=num("剩余尺寸") / rate)
        if goal not in ("自维", "进项", "新增损伤上限", "余量"):
            return result("未覆盖的问题", 待研究=goal)
        # 旧线断开优先于当前结构还能否运行。不能从单次断供推出断线。
        if goal == "自维" and previous.get("曾通过") is True and (
                x.get("结构仍在") is False or x.get("同一连续") is False):
            return result("原线结束", 残余="另按现存结构求值")
        if goal == "自维" and x.get("结构仍在") is False:
            return result("结构已散")
        if goal == "自维" and x.get("结构仍在") is not True:
            raise KeyError("结构仍在")

        measured = x.get("实测进项") is not None
        eps = num("ε") if x.get("ε") is not None or not measured else None
        if eps is not None and eps > 1:
            raise ValueError("ε 超过 1")
        if goal == "自维" and eps == 0 and x.get("恒无自转化") is True and previous.get("曾通过") is False:
            if measured and num("实测进项") > 0:
                raise ValueError("恒无自转化与正进项冲突")
            if num("储备", previous) == 0:
                out["外部进项"] = Q(0)
                if "侵蚀速率" in x and "剩余尺寸" in x and num("侵蚀速率") > 0:
                    out["匀速侵蚀剩余时间"] = num("剩余尺寸") / num("侵蚀速率")
                return result("结构性死物", 后续="转入结构阈值或侵蚀计算")
        if eps is not None and eps > 0 and x.get("恒无自转化") is True:
            raise ValueError("恒无自转化与正效率冲突")

        if measured:
            income = num("实测进项")
            out["依据"] = "实测进项"
            if x.get("恒无自转化") is True and income > 0:
                raise ValueError("恒无自转化与正进项冲突")
            if eps == 0 and income > 0:
                raise ValueError("实测进项须是自身转化所得，外供通量另记")
        else:
            if x.get("输运") is None and any(k in x for k in ("结构量", "系数", "G值")):
                out.update(作用=transfer(x), 单位=x["作用单位"])
                if x["作用单位"] != "J/拍":
                    return result("待补项", 缺项="输运", 待研究="由通道作用换算成每拍可用输运量的关系")
                if not x.get("作用角色"):
                    return result("待补项", 缺项="作用角色", 待研究="确认是否为同一拍的可用输运上限")
                if x["作用角色"] != "输运上限":
                    return result("待补项", 缺项="输运", 待研究="另给同一拍的可用输运上限")
                if out["作用"] < 0:
                    return result("待补项", 缺项="带符号通量的入向约定")
                x["输运"] = out["作用"]
            flow = num("串联效率")
            if flow > 1:
                raise ValueError("串联效率超过 1")
            limits = {"输运": num("输运"), "转化": eps * num("处理上限"), "供给": num("供给")}
            out["瓶颈"] = [k for k, v in limits.items() if v == min(limits.values())]
            income = flow * min(limits.values())
        out["外部进项"] = income
        if goal == "进项":
            return result("已求进项")
        balance = num("储备", previous)
        draw = num("提取") if balance or x.get("提取") is not None else 0
        if draw > balance:
            raise ValueError("提取超过储备")
        available = income + draw
        out["可用"] = available
        if available == 0:
            if (out.get("瓶颈") == ["供给"] and flow > 0
                    and balance == 0 and x.get("供给持续不足") is True):
                return result("环境供给不足")
            return result("本拍无可用进项，原因待判")
        daily = available - num("维持") - num("损耗")
        out["净日常"] = daily
        old = num("损伤", previous)
        cleared = num("已消去比例") if old or x.get("已消去比例") is not None else 0
        if cleared > 1:
            raise ValueError("已消去比例超过 1")
        remaining = (1-cleared) * old
        bound = daily - remaining
        out.update(净日常=daily, 旧损伤余项=remaining, 恢复差额上界=bound)
        if goal == "新增损伤上限":
            if bound < 0 or daily <= 0:
                return result("无可行非负新增损伤")
            period = num("参考期")
            if period == 0:
                return result("参考期无效")
            if num("耗时") >= period:
                return result("无可行非负新增损伤")
            return result("已求新增损伤上限", 新增损伤上限=bound)
        repair = remaining + num("新增损伤")
        net = daily - repair
        out.update(损伤=repair, 净日常=daily, 净恢复=net, R=int(net >= 0))
        if net < 0:
            return result("本拍恢复不足", Λ=Q(0))
        period = num("参考期")
        if period == 0:
            return result("参考期无效")
        margin = min(daily / available, 1 - num("耗时") / period)
        out["Λ"] = margin
        if margin <= 0:
            return result("余量未过")
        if goal == "余量":
            return result("本拍余量通过")
        if previous.get("曾通过") is not True and previous.get("曾通过") is not False:
            return result("本拍通过，前史待核", 缺项="曾通过")
        if previous.get("曾通过") is True and x.get("同一连续") is not True:
            return result("本拍通过，原线连续性待核")
        saved = num("存回")
        if saved > net:
            raise ValueError("存回超过净恢复余量")
        out["下一拍"] = {**previous, "储备": balance-draw+saved, "损伤": repair,
                        "曾通过": True}
        traits = ("自身取得", "自付恢复", "有分配机制", "自身发育")
        if any(x.get(k) is False for k in traits):
            return result("仅本拍维持通过", 未满足=[k for k in traits if x.get(k) is False])
        missing = [k for k in traits if x.get(k) is not True]
        if missing:
            return result("维持通过，自维资格待核", 缺项=missing)
        return result("自维分支通过", 后续="可继续计算分配与选择")
    except KeyError as error:
        return result("待补项", 缺项=error.args[0])

if __name__ == "__main__":
    import json
    import sys
    from pathlib import Path
    if len(sys.argv) > 1:
        rows = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8-sig"), parse_float=str)
        for row in rows:
            try:
                answer = step(row.get("前态", {}), row["输入"])
            except ValueError as error:
                answer = {"输入冲突": str(error)}
            print(row["题名"], json.dumps({k:v for k,v in answer.items() if v is not None},
                                          ensure_ascii=False, default=str))
        raise SystemExit(0)
    start = {"储备": 0, "损伤": 0, "曾通过": False}
    obs = dict(结构仍在=True, 同一连续=True, ε=1, 串联效率=1, 处理上限=12, 供给=12,
               结构量=5, 系数=2, G值=1, 作用单位="J/拍", 作用角色="输运上限", 维持=6, 损耗=1,
               已消去比例="0.5", 新增损伤=2, 耗时=1, 参考期=4, 提取=0, 存回=0,
               自身取得=True, 自付恢复=True, 有分配机制=True, 自身发育=True)

    def check(title, state, data, verdict, **values):
        out = step(state, data)
        if out["判定"] != verdict or any(out[k] != v for k,v in values.items()):
            raise AssertionError((title, out))
        print(title, verdict, "R =", out["R"], "Λ =", out["Λ"], "损伤 =", out.get("损伤"))
        return out["下一拍"]

    check("结构", start, dict(结构仍在=True, ε=0, 恒无自转化=True, 剩余尺寸=6, 侵蚀速率=2),
          "结构性死物", Λ=None, R=None, 匀速侵蚀剩余时间=3)
    check("断供", start, dict(obs, 供给=0, 供给持续不足=True), "环境供给不足")
    check("未知", start, dict(obs, 供给=0), "本拍无可用进项，原因待判")
    check("临时零转化", start, dict(obs, ε=0), "本拍无可用进项，原因待判")
    carry = check("有储备", dict(start, 储备=10), dict(obs, 供给=0, 提取=10),
                  "自维分支通过", 可用=10)
    check("储备耗尽", carry, dict(obs, 供给=0, 供给持续不足=True), "环境供给不足")
    check("原线", carry, dict(同一连续=False), "原线结束")
    check("非自付", start, dict(obs, 自付恢复=False), "仅本拍维持通过", R=1)
    check("无分配", start, dict(obs, 有分配机制=False), "仅本拍维持通过", R=1)
    check("缺观测", start, dict(obs, 自身发育=None), "维持通过，自维资格待核")
    check("超时", start, dict(obs, 耗时=4), "余量未过", R=1, Λ=0)
    check("力非能量", start, dict(obs, 作用单位="N"), "待补项", 缺项="输运")
    check("旧表等比例换算", start, dict(obs, 实测进项="100.7", 维持="65.6", 损耗="10.1",
          新增损伤=0, 自身发育=None), "维持通过，自维资格待核", Λ=Q(250,1007))
    s1 = check("第1拍", start, obs, "自维分支通过", 损伤=2, Λ=Q(3,10))
    s2 = check("第2拍", s1, obs, "自维分支通过", 损伤=3, 净恢复=0, R=1)
    check("第3拍", s2, obs, "本拍恢复不足", 损伤=Q(7,2), R=0, Λ=0)
