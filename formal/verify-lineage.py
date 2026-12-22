"""直接复用 12 月 20 日的 step；复核同一条线的旧损伤和储备。"""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
base = Path(__file__).resolve().parent.parent / 'examples/maintenance'
step = run_path(str(base/'step.py'))['step']
obs = dict(结构仍在=True, 同一连续=True, ε=1, 串联效率=1, 处理上限=12, 供给=12,
           结构量=5, 系数=2, G值=1, 作用单位="J/拍", 作用角色="输运上限", 维持=6, 损耗=1,
           已消去比例="0.5", 耗时=1, 参考期=4,
           自身取得=True, 自付恢复=True, 有分配机制=True, 自身发育=True)
def test(start, events):
    state=dict(储备=start, 损伤=3, 曾通过=True)
    log=[]
    for z,draw,save in events:
        info=step(state,dict(obs,新增损伤=z,提取=draw,存回=save))
        state=info["下一拍"]
        log.append((info["损伤"],info["R"],None if state is None else state["储备"]))
        if state is None:
            break
    return log
a=test(0,[(1,0,Q(1,2)),(2,Q(1,4),0)])
b=test(0,[(2,0,0),(1,0,Q(1,4))])
c=test(Q(1,2),[(2,Q(1,2),0),(1,0,Q(1,4))])
assert a==[(Q(5,2),1,Q(1,2)),(Q(13,4),1,Q(1,4))],a
assert b==[(Q(7,2),0,None)],b
assert c==[(Q(7,2),1,0),(Q(11,4),1,Q(1,4))],c
print('原表逐拍复核通过',a,b,c)
a3=test(0,[(1,0,Q(1,2)),(2,Q(1,4),0),(Q(7,4),Q(1,4),0)])
c3=test(Q(1,2),[(2,Q(1,2),0),(1,0,Q(1,4)),(Q(7,4),Q(1,4),Q(1,8))])
assert a3[-1]==(Q(27,8),0,None),a3
assert c3[-1]==(Q(25,8),1,Q(1,8)),c3
print('同余额、同输入，第三拍分开',a3[-1],c3[-1])
