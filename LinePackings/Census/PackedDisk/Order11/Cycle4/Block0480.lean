module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0480

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19200 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 0, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19201 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 3, 0, 0, 0, 0, 0, 2, 1] 7 127 w = true :=
  ⟨unpackHints 4 16 72 [
      (5, 0x90910a900b71982a8b055c61466d2ad227a5a89109900b71982a3b1308034a8b4c5e1a6512880356514bda0b05)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19202 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 3, 0, 0, 0, 0, 0, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19203 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 0, 3, 3, 0, 0, 0, 0, 0, 2, 1] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (75, 0x5091279015819832ff5091279015819832fca09127900b819833b05008c8a05571a547135091279015819833175091279015819833051180464a095ba944c55008c8a05571a546db509127901581983286509127901581983285838c024aa91adb5f3b5008e8a05569a549c75091279015819832f95091279015819832da5091279015819832790518e991433c5014ec73293480878a846299a09127900b819833b2a09127900b819833b15008c8a05571a546f75008c8a05571a546e35008e8a05569a549cc7d22753640120b25351291278091a30d2f845091279015819833185091279015819834657d22753640120b24037d22753640120b2404ac9e753600120b233a14112680cbab884baf5091279015819832fd50912790158198330650912790158198344d11006649117aa815c3008ce9a88d822912aa008cc8a89572250bbd11006721538b2868140288c9984fa220607f1180464a095ba91e375008c8a05571a5471a11006721538b2846da5008c8a05571a546e2009127900b8198032f1291278091a30d2f8350912790158198346414112680cbab884bc750912790158198344c008ce9a88d822912a7009127900b8198032e12914780919b0d306650912790158198328c14112680cbab884bec50912790158198328b008d09a88d7a291346009127900b819803277cead51e20224655dd11006721538b2845067cead51e20224655dc8d5ed51e60224657a37cead51e20224656e07cead51e20224656df8d5ed51e60224657b9820402564f3b5630a75008c8a05571a546b15008c8a05571a5468e5008e8a05569a549c6008cc8a89572250bbf11006641157aa40f89008cc8a89572250bb5008ce8a8956a250ce053292880834b8d4adf53292880834b8d4aed53292880834b8d4af911804551d14b270cfa0008c7a05359a10263)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19204 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 3, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19205 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 3, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19206 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 3, 0, 0, 0, 0, 0, 2, 1] 4 11 w = true :=
  ⟨unpackHints 4 16 72 [
      (12, 0xa09127900b819833130410234aab2b5f2a813d1f153640120b2285a09127900b81983312a09127900b8198345ea09127900b819833b331002439919aab4596038c24526d2ae22a6131002439958aa72db931002439958aa73c0a31002449957aa3271082a55780834b0d2787)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19207 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 0, 0, 0, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19208 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 0, 0, 0, 2, 1] 4 10 w = true :=
  ⟨unpackHints 4 16 72 [
      (7, 0x78912a900b819832f70468a249e919da2e3378912a900b819832c778912a900b819832737808ca205359a126a014dc602eac8a4b1b8b14dc602eac8a4b1b8e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19209 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 0, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19210 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 0, 0, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19211 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19212 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19213 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19214 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19215 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19216 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19217 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19218 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19219 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19220 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19221 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19222 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 1, 0, 0, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19223 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19224 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19225 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19226 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19227 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19228 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19229 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19230 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19231 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19232 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19233 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19234 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19235 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19236 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19237 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 1, 0, 0, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19238 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 0, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19239 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0480
