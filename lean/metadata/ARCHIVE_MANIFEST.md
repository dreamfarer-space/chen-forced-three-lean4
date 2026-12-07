# Goldbach `L-goldbach-cut-73ba2e7b574babbaab3c31cf` 洁净独立证明归档清单

- **归档时间**：2026-12-07 19:45:30
- **任务 ID**：`L-goldbach-cut-73ba2e7b574babbaab3c31cf`（`route_parent`: `L-goldbach-chen-forced-three`）
- **本地开发基线**：`23bf681cc35a73951b23e4b2a6fa753f536b5881`（2026-12-01 01:55 +08:00）
- **线上关闭情况**：父题 `L-goldbach-chen-forced-three`（`Conjectures.Goldbach.ChenForcedThree`）已于 `2026-12-01T11:22:48Z` 由上游 commit `767cfbc1` 合入 `main`（`proved: True`），本子题随之退出研究台开放任务队列。
- **本地证明性质**：完全独立于 `Conjectures.Goldbach.ChenForcedThree` 的 18 模块 Lean 4.36 形式化证明（Grimmelt–Teräväinen 定理 1.1 / arXiv:2508.16400 强迫三因子陈素数例外集幂节省界）。
- **已实测权威核验记录**：
  - 2026-12-07 独立审计从零全量重编通过（修复 `DraftChenFinal3.lean:L1747` 因此前守卫清洗引入的 `pow_succ'` 遮蔽后）：`LEAN_NUM_THREADS=2 lake build Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf`（全部 18 个目标 `.olean`/`.ir` 清除后从零重编，19,907 jobs，`EXIT=0`），`#print axioms Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf` 仅输出 `[propext, Classical.choice, Quot.sound]`。
  - 全量静态复扫（`tools/goldbach.py` 原生 `_GUARD_FORBIDDEN` 及无注释源码审计）：**18 个文件，`6,779,300 B`（6.465 MiB），非白名单 `guard_issues = 0`，`sorry = 0`，`admit = 0`，自定义 `axiom = 0`**（78 处局部 `set_option` 均为白名单 `maxHeartbeats`）。
- **配套文档**：
  - `SchemeA_Prerequisite_Statements.md`：按内核最小闭包（4.515 MiB）设计的 4 块均衡自然拆分（0.963 / 1.483 / 1.134 / 0.935 MiB）纯接口声明清单，便于后续跨题复用。

## 18 个核心证明模块清单

| 模块文件 | 大小 (B) | 行数 | Guard 问题 | `sorry` | SHA256 (前 16 位) |
| :--- | ---: | ---: | :---: | :---: | :--- |
| `lean/Conjectures/Cuts/Task73ba2e7b574_base.lean` | 1,874,216 | 31,641 | 0 | 0 | `a440f95e2cba04ad` |
| `lean/Conjectures/Cuts/DraftChen10.lean` | 209,091 | 3,669 | 0 | 0 | `7d71532afdedf5f9` |
| `lean/Conjectures/Cuts/DraftChen10Stage1.lean` | 227,735 | 3,548 | 0 | 0 | `5f3a4852232ed2a6` |
| `lean/Conjectures/Cuts/DraftChenCramer.lean` | 359,664 | 6,192 | 0 | 0 | `ba473820043ddaad` |
| `lean/Conjectures/Cuts/DraftChenMain.lean` | 455,685 | 6,752 | 0 | 0 | `372332c4806e824e` |
| `lean/Conjectures/Cuts/DraftChenTail.lean` | 422,524 | 6,218 | 0 | 0 | `a8ef8bd8ed9facfa` |
| `lean/Conjectures/Cuts/DraftChenStep4.lean` | 282,396 | 4,295 | 0 | 0 | `34ebe18514bea1a1` |
| `lean/Conjectures/Cuts/DraftChenStage2.lean` | 487,619 | 6,911 | 0 | 0 | `cb271be168c976ff` |
| `lean/Conjectures/Cuts/DraftChenStage2C.lean` | 671,553 | 9,902 | 0 | 0 | `4faf6d1caeb6d573` |
| `lean/Conjectures/Cuts/DraftChenStage2D.lean` | 243,235 | 3,618 | 0 | 0 | `7f77c0f06899bc20` |
| `lean/Conjectures/Cuts/DraftChenStage2E.lean` | 479,612 | 6,484 | 0 | 0 | `825048bbd8bb9c1c` |
| `lean/Conjectures/Cuts/DraftChenStage3.lean` | 33,521 | 562 | 0 | 0 | `8c6e423724e4a53f` |
| `lean/Conjectures/Cuts/ChenBridgeImpl.lean` | 240,085 | 3,557 | 0 | 0 | `7be4b2450169b007` |
| `lean/Conjectures/Cuts/DraftChenFinal1.lean` | 172,148 | 2,314 | 0 | 0 | `36246873c04b8771` |
| `lean/Conjectures/Cuts/DraftChenFinal2.lean` | 138,828 | 2,009 | 0 | 0 | `56b2b88840e4fa82` |
| `lean/Conjectures/Cuts/DraftChenFinalBrun.lean` | 347,720 | 5,129 | 0 | 0 | `ef2e89a21f61f7cc` |
| `lean/Conjectures/Cuts/DraftChenFinal3.lean` | 131,580 | 1,787 | 0 | 0 | `fd61e3abe100162f` |
| `lean/Conjectures/Cuts/Task73ba2e7b574babbaab3c31cf.lean` | 2,088 | 30 | 0 | 0 | `26d5bfd97d39c127` |

**总计**：18 个 `.lean` 模块，**6,779,300 B（6.465 MiB）**，`guard_issues = 0`，`sorry = 0`。

## 归档工具与元数据
- `tools/`：goldbach.py, closure_multifile.py, closure_probe.py, emit_closure.py, prune_single_file.py, gen_scratch_target.py
- `meta/`：ScratchKernelClosure.tsv, ScratchKernelClosure.lean, goldbach-lease.json
