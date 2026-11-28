module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.Bounds

/-! # Gram checks for row 30485 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30485_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram0_right.bind (run row30485Orientation.signs 8 0x2180816565105062508665a454615061))).map Grid.toRows)
private def box30485_15_gram46_run0 : Option (Grid 12) := box30485_15_gram46_run0Rows.map Grid.ofRows
private theorem box30485_15_gram46_run0_eq : (box30485_15_gram0_right.bind (run row30485Orientation.signs 8 0x2180816565105062508665a454615061)) = box30485_15_gram46_run0 := by decide +kernel

private theorem box30485_15_gram46_run : box30485_15_gram0_right.bind (run row30485Orientation.signs 8 0x2180816565105062508665a454615061) = box30485_15_gram46_run0 :=
  box30485_15_gram46_run0_eq

private def box30485_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram46_run0 0 0 4 5 (82630719036212) false).map Grid.toRows)
private def box30485_15_gram46_left : Option (Grid 12) := box30485_15_gram46_leftRows.map Grid.ofRows
private theorem box30485_15_gram46_left_eq : splitChild? row30485Orientation.signs box30485_15_gram46_run0 0 0 4 5 (82630719036212) false = box30485_15_gram46_left := by decide +kernel

private def box30485_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram46_run0 0 0 4 5 (82630719036212) true).map Grid.toRows)
private def box30485_15_gram46_right : Option (Grid 12) := box30485_15_gram46_rightRows.map Grid.ofRows
private theorem box30485_15_gram46_right_eq : splitChild? row30485Orientation.signs box30485_15_gram46_run0 0 0 4 5 (82630719036212) true = box30485_15_gram46_right := by decide +kernel

private theorem box30485_15_gram47_run : box30485_15_gram46_left.bind (run row30485Orientation.signs 0 0x0) = box30485_15_gram46_left :=
  run_from_zero row30485Orientation.signs 0 box30485_15_gram46_left

private def box30485_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram46_left 0 0 4 5 (56253545494907) false).map Grid.toRows)
private def box30485_15_gram47_left : Option (Grid 12) := box30485_15_gram47_leftRows.map Grid.ofRows
private theorem box30485_15_gram47_left_eq : splitChild? row30485Orientation.signs box30485_15_gram46_left 0 0 4 5 (56253545494907) false = box30485_15_gram47_left := by decide +kernel

private def box30485_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram46_left 0 0 4 5 (56253545494907) true).map Grid.toRows)
private def box30485_15_gram47_right : Option (Grid 12) := box30485_15_gram47_rightRows.map Grid.ofRows
private theorem box30485_15_gram47_right_eq : splitChild? row30485Orientation.signs box30485_15_gram46_left 0 0 4 5 (56253545494907) true = box30485_15_gram47_right := by decide +kernel

private theorem box30485_15_gram48_run : box30485_15_gram47_left.bind (run row30485Orientation.signs 0 0x0) = box30485_15_gram47_left :=
  run_from_zero row30485Orientation.signs 0 box30485_15_gram47_left

private def box30485_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram47_left 0 0 5 6 (131811906316068) false).map Grid.toRows)
private def box30485_15_gram48_left : Option (Grid 12) := box30485_15_gram48_leftRows.map Grid.ofRows
private theorem box30485_15_gram48_left_eq : splitChild? row30485Orientation.signs box30485_15_gram47_left 0 0 5 6 (131811906316068) false = box30485_15_gram48_left := by decide +kernel

private def box30485_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram47_left 0 0 5 6 (131811906316068) true).map Grid.toRows)
private def box30485_15_gram48_right : Option (Grid 12) := box30485_15_gram48_rightRows.map Grid.ofRows
private theorem box30485_15_gram48_right_eq : splitChild? row30485Orientation.signs box30485_15_gram47_left 0 0 5 6 (131811906316068) true = box30485_15_gram48_right := by decide +kernel

private def box30485_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram48_left.bind (run row30485Orientation.signs 2 0xb2658165))).map Grid.toRows)
private def box30485_15_gram49_run0 : Option (Grid 12) := box30485_15_gram49_run0Rows.map Grid.ofRows
private theorem box30485_15_gram49_run0_eq : (box30485_15_gram48_left.bind (run row30485Orientation.signs 2 0xb2658165)) = box30485_15_gram49_run0 := by decide +kernel

private theorem box30485_15_gram49_run : box30485_15_gram48_left.bind (run row30485Orientation.signs 2 0xb2658165) = box30485_15_gram49_run0 :=
  box30485_15_gram49_run0_eq

private def box30485_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram49_run0 0 0 4 5 (43064958724254) false).map Grid.toRows)
private def box30485_15_gram49_left : Option (Grid 12) := box30485_15_gram49_leftRows.map Grid.ofRows
private theorem box30485_15_gram49_left_eq : splitChild? row30485Orientation.signs box30485_15_gram49_run0 0 0 4 5 (43064958724254) false = box30485_15_gram49_left := by decide +kernel

private def box30485_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram49_run0 0 0 4 5 (43064958724254) true).map Grid.toRows)
private def box30485_15_gram49_right : Option (Grid 12) := box30485_15_gram49_rightRows.map Grid.ofRows
private theorem box30485_15_gram49_right_eq : splitChild? row30485Orientation.signs box30485_15_gram49_run0 0 0 4 5 (43064958724254) true = box30485_15_gram49_right := by decide +kernel

private def box30485_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram49_left.bind (run row30485Orientation.signs 32 0x32a8a397a2973297a38792b697b596b582b5b895a964b75487939873b4929652b842984297428742954275428451812074b9b7a9b2a995b7b497a29792b642b696b5b475b794b29495749274a9648254215474929652b742974275428451812095b7b49792b642b696b5b475b794b294957492749654b762754295ba92b642b6b4659574a56496547654925432542154b452))).map Grid.toRows)
private def box30485_15_gram50_run0 : Option (Grid 12) := box30485_15_gram50_run0Rows.map Grid.ofRows
private theorem box30485_15_gram50_run0_eq : (box30485_15_gram49_left.bind (run row30485Orientation.signs 32 0x32a8a397a2973297a38792b697b596b582b5b895a964b75487939873b4929652b842984297428742954275428451812074b9b7a9b2a995b7b497a29792b642b696b5b475b794b29495749274a9648254215474929652b742974275428451812095b7b49792b642b696b5b475b794b294957492749654b762754295ba92b642b6b4659574a56496547654925432542154b452)) = box30485_15_gram50_run0 := by decide +kernel

private def box30485_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram50_run0.bind (run row30485Orientation.signs 32 0x32a8a397a2973297a38792b697b596b582b5b895a964b75487939873b4929652b842984297428742954275428451812074b9b7a9b2a995b7b497a29792b642b696b5b475b794b29495749274a96482542154))).map Grid.toRows)
private def box30485_15_gram50_run32 : Option (Grid 12) := box30485_15_gram50_run32Rows.map Grid.ofRows
private theorem box30485_15_gram50_run32_eq : (box30485_15_gram50_run0.bind (run row30485Orientation.signs 32 0x32a8a397a2973297a38792b697b596b582b5b895a964b75487939873b4929652b842984297428742954275428451812074b9b7a9b2a995b7b497a29792b642b696b5b475b794b29495749274a96482542154)) = box30485_15_gram50_run32 := by decide +kernel

private def box30485_15_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram50_run32.bind (run row30485Orientation.signs 9 0x32a8a397a2973297a38792b697b596b582b5))).map Grid.toRows)
private def box30485_15_gram50_run64 : Option (Grid 12) := box30485_15_gram50_run64Rows.map Grid.ofRows
private theorem box30485_15_gram50_run64_eq : (box30485_15_gram50_run32.bind (run row30485Orientation.signs 9 0x32a8a397a2973297a38792b697b596b582b5)) = box30485_15_gram50_run64 := by decide +kernel

private theorem box30485_15_gram50_run : box30485_15_gram49_left.bind (run row30485Orientation.signs 73 0x32a8a397a2973297a38792b697b596b582b5b895a964b75487939873b4929652b842984297428742954275428451812074b9b7a9b2a995b7b497a29792b642b696b5b475b794b29495749274a9648254215474929652b742974275428451812095b7b49792b642b696b5b475b794b294957492749654b762754295ba92b642b6b4659574a56496547654925432542154b452) = box30485_15_gram50_run64 :=
  run_from_eq row30485Orientation.signs 32 41 0x32a8a397a2973297a38792b697b596b582b5b895a964b75487939873b4929652b842984297428742954275428451812074b9b7a9b2a995b7b497a29792b642b696b5b475b794b29495749274a9648254215474929652b742974275428451812095b7b49792b642b696b5b475b794b294957492749654b762754295ba92b642b6b4659574a56496547654925432542154b452 box30485_15_gram50_run0_eq (run_from_eq row30485Orientation.signs 32 9 0x32a8a397a2973297a38792b697b596b582b5b895a964b75487939873b4929652b842984297428742954275428451812074b9b7a9b2a995b7b497a29792b642b696b5b475b794b29495749274a96482542154 box30485_15_gram50_run32_eq (box30485_15_gram50_run64_eq))

def box30485_15_gram50 : Tree 12 := .close 73 0x32a8a397a2973297a38792b697b596b582b5b895a964b75487939873b4929652b842984297428742954275428451812074b9b7a9b2a995b7b497a29792b642b696b5b475b794b29495749274a9648254215474929652b742974275428451812095b7b49792b642b696b5b475b794b294957492749654b762754295ba92b642b6b4659574a56496547654925432542154b452
private theorem box30485_15_gram50_checked : box30485_15_gram50.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box30485_15_gram50_run (by decide +kernel)

private def box30485_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram49_right.bind (run row30485Orientation.signs 18 0x2180b85081207054a382b052506161a49274a254a15421544082b4a584654265a5649254))).map Grid.toRows)
private def box30485_15_gram51_run0 : Option (Grid 12) := box30485_15_gram51_run0Rows.map Grid.ofRows
private theorem box30485_15_gram51_run0_eq : (box30485_15_gram49_right.bind (run row30485Orientation.signs 18 0x2180b85081207054a382b052506161a49274a254a15421544082b4a584654265a5649254)) = box30485_15_gram51_run0 := by decide +kernel

private theorem box30485_15_gram51_run : box30485_15_gram49_right.bind (run row30485Orientation.signs 18 0x2180b85081207054a382b052506161a49274a254a15421544082b4a584654265a5649254) = box30485_15_gram51_run0 :=
  box30485_15_gram51_run0_eq

private def box30485_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram51_run0 0 0 5 6 (121048622690365) false).map Grid.toRows)
private def box30485_15_gram51_left : Option (Grid 12) := box30485_15_gram51_leftRows.map Grid.ofRows
private theorem box30485_15_gram51_left_eq : splitChild? row30485Orientation.signs box30485_15_gram51_run0 0 0 5 6 (121048622690365) false = box30485_15_gram51_left := by decide +kernel

private def box30485_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram51_run0 0 0 5 6 (121048622690365) true).map Grid.toRows)
private def box30485_15_gram51_right : Option (Grid 12) := box30485_15_gram51_rightRows.map Grid.ofRows
private theorem box30485_15_gram51_right_eq : splitChild? row30485Orientation.signs box30485_15_gram51_run0 0 0 5 6 (121048622690365) true = box30485_15_gram51_right := by decide +kernel

private def box30485_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram51_left.bind (run row30485Orientation.signs 32 0x20949274907374924072974274ba92baa2b9b7a9a9b7ba97b497a29792b696b5a964965470629652b742954295b7b49792b690b692749654b0526052b74275427042b7a9b49742b6b7a5b465b265a5647654b7627650))).map Grid.toRows)
private def box30485_15_gram52_run0 : Option (Grid 12) := box30485_15_gram52_run0Rows.map Grid.ofRows
private theorem box30485_15_gram52_run0_eq : (box30485_15_gram51_left.bind (run row30485Orientation.signs 32 0x20949274907374924072974274ba92baa2b9b7a9a9b7ba97b497a29792b696b5a964965470629652b742954295b7b49792b690b692749654b0526052b74275427042b7a9b49742b6b7a5b465b265a5647654b7627650)) = box30485_15_gram52_run0 := by decide +kernel

private def box30485_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram52_run0.bind (run row30485Orientation.signs 11 0x20949274907374924072974274ba92baa2b9b7a9a9b7))).map Grid.toRows)
private def box30485_15_gram52_run32 : Option (Grid 12) := box30485_15_gram52_run32Rows.map Grid.ofRows
private theorem box30485_15_gram52_run32_eq : (box30485_15_gram52_run0.bind (run row30485Orientation.signs 11 0x20949274907374924072974274ba92baa2b9b7a9a9b7)) = box30485_15_gram52_run32 := by decide +kernel

private theorem box30485_15_gram52_run : box30485_15_gram51_left.bind (run row30485Orientation.signs 43 0x20949274907374924072974274ba92baa2b9b7a9a9b7ba97b497a29792b696b5a964965470629652b742954295b7b49792b690b692749654b0526052b74275427042b7a9b49742b6b7a5b465b265a5647654b7627650) = box30485_15_gram52_run32 :=
  run_from_eq row30485Orientation.signs 32 11 0x20949274907374924072974274ba92baa2b9b7a9a9b7ba97b497a29792b696b5a964965470629652b742954295b7b49792b690b692749654b0526052b74275427042b7a9b49742b6b7a5b465b265a5647654b7627650 box30485_15_gram52_run0_eq (box30485_15_gram52_run32_eq)

def box30485_15_gram52 : Tree 12 := .close 43 0x20949274907374924072974274ba92baa2b9b7a9a9b7ba97b497a29792b696b5a964965470629652b742954295b7b49792b690b692749654b0526052b74275427042b7a9b49742b6b7a5b465b265a5647654b7627650
private theorem box30485_15_gram52_checked : box30485_15_gram52.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box30485_15_gram52_run (by decide +kernel)

private def box30485_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram51_right.bind (run row30485Orientation.signs 32 0x526121b9b2a9a9b7ba97a29792b691b696b5b185b794957492749174a96496b295b2749296827562b4526152b74297429832b26182514251b82176212180812071208210321095ba92baa2b931a8a29792b621b6b185b865b465b265816596547054756280625062605250617650))).map Grid.toRows)
private def box30485_15_gram53_run0 : Option (Grid 12) := box30485_15_gram53_run0Rows.map Grid.ofRows
private theorem box30485_15_gram53_run0_eq : (box30485_15_gram51_right.bind (run row30485Orientation.signs 32 0x526121b9b2a9a9b7ba97a29792b691b696b5b185b794957492749174a96496b295b2749296827562b4526152b74297429832b26182514251b82176212180812071208210321095ba92baa2b931a8a29792b621b6b185b865b465b265816596547054756280625062605250617650)) = box30485_15_gram53_run0 := by decide +kernel

private def box30485_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram53_run0.bind (run row30485Orientation.signs 23 0x526121b9b2a9a9b7ba97a29792b691b696b5b185b794957492749174a96496b295b2749296827562b4526152b742))).map Grid.toRows)
private def box30485_15_gram53_run32 : Option (Grid 12) := box30485_15_gram53_run32Rows.map Grid.ofRows
private theorem box30485_15_gram53_run32_eq : (box30485_15_gram53_run0.bind (run row30485Orientation.signs 23 0x526121b9b2a9a9b7ba97a29792b691b696b5b185b794957492749174a96496b295b2749296827562b4526152b742)) = box30485_15_gram53_run32 := by decide +kernel

private theorem box30485_15_gram53_run : box30485_15_gram51_right.bind (run row30485Orientation.signs 55 0x526121b9b2a9a9b7ba97a29792b691b696b5b185b794957492749174a96496b295b2749296827562b4526152b74297429832b26182514251b82176212180812071208210321095ba92baa2b931a8a29792b621b6b185b865b465b265816596547054756280625062605250617650) = box30485_15_gram53_run32 :=
  run_from_eq row30485Orientation.signs 32 23 0x526121b9b2a9a9b7ba97a29792b691b696b5b185b794957492749174a96496b295b2749296827562b4526152b74297429832b26182514251b82176212180812071208210321095ba92baa2b931a8a29792b621b6b185b865b465b265816596547054756280625062605250617650 box30485_15_gram53_run0_eq (box30485_15_gram53_run32_eq)

def box30485_15_gram53 : Tree 12 := .close 55 0x526121b9b2a9a9b7ba97a29792b691b696b5b185b794957492749174a96496b295b2749296827562b4526152b74297429832b26182514251b82176212180812071208210321095ba92baa2b931a8a29792b621b6b185b865b465b265816596547054756280625062605250617650
private theorem box30485_15_gram53_checked : box30485_15_gram53.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box30485_15_gram53_run (by decide +kernel)

def box30485_15_gram51 : Tree 12 := .split 18 0x2180b85081207054a382b052506161a49274a254a15421544082b4a584654265a5649254 5 6 (121048622690365) box30485_15_gram52 box30485_15_gram53
private theorem box30485_15_gram51_checked : box30485_15_gram51.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box30485_15_gram51_run box30485_15_gram51_left_eq box30485_15_gram51_right_eq box30485_15_gram52_checked box30485_15_gram53_checked

def box30485_15_gram49 : Tree 12 := .split 2 0xb2658165 4 5 (43064958724254) box30485_15_gram50 box30485_15_gram51
private theorem box30485_15_gram49_checked : box30485_15_gram49.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box30485_15_gram49_run box30485_15_gram49_left_eq box30485_15_gram49_right_eq box30485_15_gram50_checked box30485_15_gram51_checked

private def box30485_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram48_right.bind (run row30485Orientation.signs 3 0x806260525061))).map Grid.toRows)
private def box30485_15_gram54_run0 : Option (Grid 12) := box30485_15_gram54_run0Rows.map Grid.ofRows
private theorem box30485_15_gram54_run0_eq : (box30485_15_gram48_right.bind (run row30485Orientation.signs 3 0x806260525061)) = box30485_15_gram54_run0 := by decide +kernel

private theorem box30485_15_gram54_run : box30485_15_gram48_right.bind (run row30485Orientation.signs 3 0x806260525061) = box30485_15_gram54_run0 :=
  box30485_15_gram54_run0_eq

def box30485_15_gram54 : Tree 12 := .close 3 0x806260525061
private theorem box30485_15_gram54_checked : box30485_15_gram54.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box30485_15_gram54_run (by decide +kernel)

def box30485_15_gram48 : Tree 12 := .split 0 0x0 5 6 (131811906316068) box30485_15_gram49 box30485_15_gram54
private theorem box30485_15_gram48_checked : box30485_15_gram48.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box30485_15_gram48_run box30485_15_gram48_left_eq box30485_15_gram48_right_eq box30485_15_gram49_checked box30485_15_gram54_checked

private def box30485_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram47_right.bind (run row30485Orientation.signs 5 0x91a4a15465a4a5649154))).map Grid.toRows)
private def box30485_15_gram55_run0 : Option (Grid 12) := box30485_15_gram55_run0Rows.map Grid.ofRows
private theorem box30485_15_gram55_run0_eq : (box30485_15_gram47_right.bind (run row30485Orientation.signs 5 0x91a4a15465a4a5649154)) = box30485_15_gram55_run0 := by decide +kernel

private theorem box30485_15_gram55_run : box30485_15_gram47_right.bind (run row30485Orientation.signs 5 0x91a4a15465a4a5649154) = box30485_15_gram55_run0 :=
  box30485_15_gram55_run0_eq

private def box30485_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram55_run0 0 0 5 6 (124997380437564) false).map Grid.toRows)
private def box30485_15_gram55_left : Option (Grid 12) := box30485_15_gram55_leftRows.map Grid.ofRows
private theorem box30485_15_gram55_left_eq : splitChild? row30485Orientation.signs box30485_15_gram55_run0 0 0 5 6 (124997380437564) false = box30485_15_gram55_left := by decide +kernel

private def box30485_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram55_run0 0 0 5 6 (124997380437564) true).map Grid.toRows)
private def box30485_15_gram55_right : Option (Grid 12) := box30485_15_gram55_rightRows.map Grid.ofRows
private theorem box30485_15_gram55_right_eq : splitChild? row30485Orientation.signs box30485_15_gram55_run0 0 0 5 6 (124997380437564) true = box30485_15_gram55_right := by decide +kernel

private def box30485_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram55_left.bind (run row30485Orientation.signs 32 0xb7a995b7b49742b621b640a6b475b175216576a461a4a574a174a564a1547154a054608275626052b74270b15471ba61b0615061745140517120a1b7a0b7b49742b621b640a682b5b475b17576a461a4a564a1547154a05460827562b0526052b74270b1547150617451b8a07120a1b7a0b7b49742b682b5b475b17576a47154a0544072756270625062b742b061745140512180b85071bab7a9b497b18576a46082b7627562b7427451812071a9a0b7b49782b576a491747562b74274518051b85071a9b49776507120b76275627062b052605250617650917470547562506221807650712070546082405182b5b850b052b865b465b26581652165))).map Grid.toRows)
private def box30485_15_gram56_run0 : Option (Grid 12) := box30485_15_gram56_run0Rows.map Grid.ofRows
private theorem box30485_15_gram56_run0_eq : (box30485_15_gram55_left.bind (run row30485Orientation.signs 32 0xb7a995b7b49742b621b640a6b475b175216576a461a4a574a174a564a1547154a054608275626052b74270b15471ba61b0615061745140517120a1b7a0b7b49742b621b640a682b5b475b17576a461a4a564a1547154a05460827562b0526052b74270b1547150617451b8a07120a1b7a0b7b49742b682b5b475b17576a47154a0544072756270625062b742b061745140512180b85071bab7a9b497b18576a46082b7627562b7427451812071a9a0b7b49782b576a491747562b74274518051b85071a9b49776507120b76275627062b052605250617650917470547562506221807650712070546082405182b5b850b052b865b465b26581652165)) = box30485_15_gram56_run0 := by decide +kernel

private def box30485_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram56_run0.bind (run row30485Orientation.signs 32 0xb7a995b7b49742b621b640a6b475b175216576a461a4a574a174a564a1547154a054608275626052b74270b15471ba61b0615061745140517120a1b7a0b7b49742b621b640a682b5b475b17576a461a4a564a1547154a05460827562b0526052b74270b1547150617451b8a07120a1b7a0b7b49742b682b5b475b17576a47154a0544072756270625062b742b061745140512180b85071bab7a9b497b18576a46082b7627562b7427451812071a9a0b7b49782b576a491747562b742))).map Grid.toRows)
private def box30485_15_gram56_run32 : Option (Grid 12) := box30485_15_gram56_run32Rows.map Grid.ofRows
private theorem box30485_15_gram56_run32_eq : (box30485_15_gram56_run0.bind (run row30485Orientation.signs 32 0xb7a995b7b49742b621b640a6b475b175216576a461a4a574a174a564a1547154a054608275626052b74270b15471ba61b0615061745140517120a1b7a0b7b49742b621b640a682b5b475b17576a461a4a564a1547154a05460827562b0526052b74270b1547150617451b8a07120a1b7a0b7b49742b682b5b475b17576a47154a0544072756270625062b742b061745140512180b85071bab7a9b497b18576a46082b7627562b7427451812071a9a0b7b49782b576a491747562b742)) = box30485_15_gram56_run32 := by decide +kernel

private def box30485_15_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram56_run32.bind (run row30485Orientation.signs 32 0xb7a995b7b49742b621b640a6b475b175216576a461a4a574a174a564a1547154a054608275626052b74270b15471ba61b0615061745140517120a1b7a0b7b49742b621b640a682b5b475b17576a461a4a564a1547154a05460827562b0526052b74270b1547150617451b8a07120a1b7a0b7b49742b682b5b475b175))).map Grid.toRows)
private def box30485_15_gram56_run64 : Option (Grid 12) := box30485_15_gram56_run64Rows.map Grid.ofRows
private theorem box30485_15_gram56_run64_eq : (box30485_15_gram56_run32.bind (run row30485Orientation.signs 32 0xb7a995b7b49742b621b640a6b475b175216576a461a4a574a174a564a1547154a054608275626052b74270b15471ba61b0615061745140517120a1b7a0b7b49742b621b640a682b5b475b17576a461a4a564a1547154a05460827562b0526052b74270b1547150617451b8a07120a1b7a0b7b49742b682b5b475b175)) = box30485_15_gram56_run64 := by decide +kernel

private def box30485_15_gram56_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram56_run64.bind (run row30485Orientation.signs 30 0xb7a995b7b49742b621b640a6b475b175216576a461a4a574a174a564a1547154a054608275626052b74270b15471ba61b0615061745140517120a1b7))).map Grid.toRows)
private def box30485_15_gram56_run96 : Option (Grid 12) := box30485_15_gram56_run96Rows.map Grid.ofRows
private theorem box30485_15_gram56_run96_eq : (box30485_15_gram56_run64.bind (run row30485Orientation.signs 30 0xb7a995b7b49742b621b640a6b475b175216576a461a4a574a174a564a1547154a054608275626052b74270b15471ba61b0615061745140517120a1b7)) = box30485_15_gram56_run96 := by decide +kernel

private theorem box30485_15_gram56_run : box30485_15_gram55_left.bind (run row30485Orientation.signs 126 0xb7a995b7b49742b621b640a6b475b175216576a461a4a574a174a564a1547154a054608275626052b74270b15471ba61b0615061745140517120a1b7a0b7b49742b621b640a682b5b475b17576a461a4a564a1547154a05460827562b0526052b74270b1547150617451b8a07120a1b7a0b7b49742b682b5b475b17576a47154a0544072756270625062b742b061745140512180b85071bab7a9b497b18576a46082b7627562b7427451812071a9a0b7b49782b576a491747562b74274518051b85071a9b49776507120b76275627062b052605250617650917470547562506221807650712070546082405182b5b850b052b865b465b26581652165) = box30485_15_gram56_run96 :=
  run_from_eq row30485Orientation.signs 32 94 0xb7a995b7b49742b621b640a6b475b175216576a461a4a574a174a564a1547154a054608275626052b74270b15471ba61b0615061745140517120a1b7a0b7b49742b621b640a682b5b475b17576a461a4a564a1547154a05460827562b0526052b74270b1547150617451b8a07120a1b7a0b7b49742b682b5b475b17576a47154a0544072756270625062b742b061745140512180b85071bab7a9b497b18576a46082b7627562b7427451812071a9a0b7b49782b576a491747562b74274518051b85071a9b49776507120b76275627062b052605250617650917470547562506221807650712070546082405182b5b850b052b865b465b26581652165 box30485_15_gram56_run0_eq (run_from_eq row30485Orientation.signs 32 62 0xb7a995b7b49742b621b640a6b475b175216576a461a4a574a174a564a1547154a054608275626052b74270b15471ba61b0615061745140517120a1b7a0b7b49742b621b640a682b5b475b17576a461a4a564a1547154a05460827562b0526052b74270b1547150617451b8a07120a1b7a0b7b49742b682b5b475b17576a47154a0544072756270625062b742b061745140512180b85071bab7a9b497b18576a46082b7627562b7427451812071a9a0b7b49782b576a491747562b742 box30485_15_gram56_run32_eq (run_from_eq row30485Orientation.signs 32 30 0xb7a995b7b49742b621b640a6b475b175216576a461a4a574a174a564a1547154a054608275626052b74270b15471ba61b0615061745140517120a1b7a0b7b49742b621b640a682b5b475b17576a461a4a564a1547154a05460827562b0526052b74270b1547150617451b8a07120a1b7a0b7b49742b682b5b475b175 box30485_15_gram56_run64_eq (box30485_15_gram56_run96_eq)))

private def box30485_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram56_run96 0 0 4 5 (65681042755451) false).map Grid.toRows)
private def box30485_15_gram56_left : Option (Grid 12) := box30485_15_gram56_leftRows.map Grid.ofRows
private theorem box30485_15_gram56_left_eq : splitChild? row30485Orientation.signs box30485_15_gram56_run96 0 0 4 5 (65681042755451) false = box30485_15_gram56_left := by decide +kernel

private def box30485_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram56_run96 0 0 4 5 (65681042755451) true).map Grid.toRows)
private def box30485_15_gram56_right : Option (Grid 12) := box30485_15_gram56_rightRows.map Grid.ofRows
private theorem box30485_15_gram56_right_eq : splitChild? row30485Orientation.signs box30485_15_gram56_run96 0 0 4 5 (65681042755451) true = box30485_15_gram56_right := by decide +kernel

private def box30485_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram56_left.bind (run row30485Orientation.signs 31 0x7541712070bab7a9a0b721b674a5a975b175b265b7a475a465a461a4a574a174a564a954a154a0547562b052b742b471ba61b06150617451405150417120))).map Grid.toRows)
private def box30485_15_gram57_run0 : Option (Grid 12) := box30485_15_gram57_run0Rows.map Grid.ofRows
private theorem box30485_15_gram57_run0_eq : (box30485_15_gram56_left.bind (run row30485Orientation.signs 31 0x7541712070bab7a9a0b721b674a5a975b175b265b7a475a465a461a4a574a174a564a954a154a0547562b052b742b471ba61b06150617451405150417120)) = box30485_15_gram57_run0 := by decide +kernel

private theorem box30485_15_gram57_run : box30485_15_gram56_left.bind (run row30485Orientation.signs 31 0x7541712070bab7a9a0b721b674a5a975b175b265b7a475a465a461a4a574a174a564a954a154a0547562b052b742b471ba61b06150617451405150417120) = box30485_15_gram57_run0 :=
  box30485_15_gram57_run0_eq

def box30485_15_gram57 : Tree 12 := .close 31 0x7541712070bab7a9a0b721b674a5a975b175b265b7a475a465a461a4a574a174a564a954a154a0547562b052b742b471ba61b06150617451405150417120
private theorem box30485_15_gram57_checked : box30485_15_gram57.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram56_left = true :=
  Tree.checkToFrom_close_eq box30485_15_gram57_run (by decide +kernel)

private def box30485_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram56_right.bind (run row30485Orientation.signs 3 0xa75474517541))).map Grid.toRows)
private def box30485_15_gram58_run0 : Option (Grid 12) := box30485_15_gram58_run0Rows.map Grid.ofRows
private theorem box30485_15_gram58_run0_eq : (box30485_15_gram56_right.bind (run row30485Orientation.signs 3 0xa75474517541)) = box30485_15_gram58_run0 := by decide +kernel

private theorem box30485_15_gram58_run : box30485_15_gram56_right.bind (run row30485Orientation.signs 3 0xa75474517541) = box30485_15_gram58_run0 :=
  box30485_15_gram58_run0_eq

def box30485_15_gram58 : Tree 12 := .close 3 0xa75474517541
private theorem box30485_15_gram58_checked : box30485_15_gram58.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box30485_15_gram58_run (by decide +kernel)

def box30485_15_gram56 : Tree 12 := .split 126 0xb7a995b7b49742b621b640a6b475b175216576a461a4a574a174a564a1547154a054608275626052b74270b15471ba61b0615061745140517120a1b7a0b7b49742b621b640a682b5b475b17576a461a4a564a1547154a05460827562b0526052b74270b1547150617451b8a07120a1b7a0b7b49742b682b5b475b17576a47154a0544072756270625062b742b061745140512180b85071bab7a9b497b18576a46082b7627562b7427451812071a9a0b7b49782b576a491747562b74274518051b85071a9b49776507120b76275627062b052605250617650917470547562506221807650712070546082405182b5b850b052b865b465b26581652165 4 5 (65681042755451) box30485_15_gram57 box30485_15_gram58
private theorem box30485_15_gram56_checked : box30485_15_gram56.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box30485_15_gram56_run box30485_15_gram56_left_eq box30485_15_gram56_right_eq box30485_15_gram57_checked box30485_15_gram58_checked

private def box30485_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram55_right.bind (run row30485Orientation.signs 4 0x821021b6b2658165))).map Grid.toRows)
private def box30485_15_gram59_run0 : Option (Grid 12) := box30485_15_gram59_run0Rows.map Grid.ofRows
private theorem box30485_15_gram59_run0_eq : (box30485_15_gram55_right.bind (run row30485Orientation.signs 4 0x821021b6b2658165)) = box30485_15_gram59_run0 := by decide +kernel

private theorem box30485_15_gram59_run : box30485_15_gram55_right.bind (run row30485Orientation.signs 4 0x821021b6b2658165) = box30485_15_gram59_run0 :=
  box30485_15_gram59_run0_eq

def box30485_15_gram59 : Tree 12 := .close 4 0x821021b6b2658165
private theorem box30485_15_gram59_checked : box30485_15_gram59.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box30485_15_gram59_run (by decide +kernel)

def box30485_15_gram55 : Tree 12 := .split 5 0x91a4a15465a4a5649154 5 6 (124997380437564) box30485_15_gram56 box30485_15_gram59
private theorem box30485_15_gram55_checked : box30485_15_gram55.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box30485_15_gram55_run box30485_15_gram55_left_eq box30485_15_gram55_right_eq box30485_15_gram56_checked box30485_15_gram59_checked

def box30485_15_gram47 : Tree 12 := .split 0 0x0 4 5 (56253545494907) box30485_15_gram48 box30485_15_gram55
private theorem box30485_15_gram47_checked : box30485_15_gram47.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box30485_15_gram47_run box30485_15_gram47_left_eq box30485_15_gram47_right_eq box30485_15_gram48_checked box30485_15_gram55_checked

private def box30485_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram46_right.bind (run row30485Orientation.signs 8 0x7052704275417120216565a470544051))).map Grid.toRows)
private def box30485_15_gram60_run0 : Option (Grid 12) := box30485_15_gram60_run0Rows.map Grid.ofRows
private theorem box30485_15_gram60_run0_eq : (box30485_15_gram46_right.bind (run row30485Orientation.signs 8 0x7052704275417120216565a470544051)) = box30485_15_gram60_run0 := by decide +kernel

private theorem box30485_15_gram60_run : box30485_15_gram46_right.bind (run row30485Orientation.signs 8 0x7052704275417120216565a470544051) = box30485_15_gram60_run0 :=
  box30485_15_gram60_run0_eq

def box30485_15_gram60 : Tree 12 := .close 8 0x7052704275417120216565a470544051
private theorem box30485_15_gram60_checked : box30485_15_gram60.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box30485_15_gram60_run (by decide +kernel)

def box30485_15_gram46 : Tree 12 := .split 8 0x2180816565105062508665a454615061 4 5 (82630719036212) box30485_15_gram47 box30485_15_gram60
theorem box30485_15_gram46_checked : box30485_15_gram46.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_15_gram46_run box30485_15_gram46_left_eq box30485_15_gram46_right_eq box30485_15_gram47_checked box30485_15_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
