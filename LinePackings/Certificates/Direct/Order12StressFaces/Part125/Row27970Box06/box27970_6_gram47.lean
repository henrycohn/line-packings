module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

/-! # Gram checks for row 27970 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram46_left.bind (run row27970Orientation.signs 1 0xb781))).map Grid.toRows)
private def box27970_6_gram47_run0 : Option (Grid 12) := box27970_6_gram47_run0Rows.map Grid.ofRows
private theorem box27970_6_gram47_run0_eq : (box27970_6_gram46_left.bind (run row27970Orientation.signs 1 0xb781)) = box27970_6_gram47_run0 := by decide +kernel

private theorem box27970_6_gram47_run : box27970_6_gram46_left.bind (run row27970Orientation.signs 1 0xb781) = box27970_6_gram47_run0 :=
  box27970_6_gram47_run0_eq

private def box27970_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram47_run0 0 0 3 11 (-89930292986378) false).map Grid.toRows)
private def box27970_6_gram47_left : Option (Grid 12) := box27970_6_gram47_leftRows.map Grid.ofRows
private theorem box27970_6_gram47_left_eq : splitChild? row27970Orientation.signs box27970_6_gram47_run0 0 0 3 11 (-89930292986378) false = box27970_6_gram47_left := by decide +kernel

private def box27970_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram47_run0 0 0 3 11 (-89930292986378) true).map Grid.toRows)
private def box27970_6_gram47_right : Option (Grid 12) := box27970_6_gram47_rightRows.map Grid.ofRows
private theorem box27970_6_gram47_right_eq : splitChild? row27970Orientation.signs box27970_6_gram47_run0 0 0 3 11 (-89930292986378) true = box27970_6_gram47_right := by decide +kernel

private def box27970_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram47_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_6_gram48_run0 : Option (Grid 12) := box27970_6_gram48_run0Rows.map Grid.ofRows
private theorem box27970_6_gram48_run0_eq : (box27970_6_gram47_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_6_gram48_run0 := by decide +kernel

private theorem box27970_6_gram48_run : box27970_6_gram47_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_6_gram48_run0 :=
  box27970_6_gram48_run0_eq

private def box27970_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram48_run0 0 0 1 11 (43314563253689) false).map Grid.toRows)
private def box27970_6_gram48_left : Option (Grid 12) := box27970_6_gram48_leftRows.map Grid.ofRows
private theorem box27970_6_gram48_left_eq : splitChild? row27970Orientation.signs box27970_6_gram48_run0 0 0 1 11 (43314563253689) false = box27970_6_gram48_left := by decide +kernel

private def box27970_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram48_run0 0 0 1 11 (43314563253689) true).map Grid.toRows)
private def box27970_6_gram48_right : Option (Grid 12) := box27970_6_gram48_rightRows.map Grid.ofRows
private theorem box27970_6_gram48_right_eq : splitChild? row27970Orientation.signs box27970_6_gram48_run0 0 0 1 11 (43314563253689) true = box27970_6_gram48_right := by decide +kernel

private def box27970_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram48_left.bind (run row27970Orientation.signs 13 0xb781768161b843b7819373b1b78191b3819361b091b8b451b031))).map Grid.toRows)
private def box27970_6_gram49_run0 : Option (Grid 12) := box27970_6_gram49_run0Rows.map Grid.ofRows
private theorem box27970_6_gram49_run0_eq : (box27970_6_gram48_left.bind (run row27970Orientation.signs 13 0xb781768161b843b7819373b1b78191b3819361b091b8b451b031)) = box27970_6_gram49_run0 := by decide +kernel

private theorem box27970_6_gram49_run : box27970_6_gram48_left.bind (run row27970Orientation.signs 13 0xb781768161b843b7819373b1b78191b3819361b091b8b451b031) = box27970_6_gram49_run0 :=
  box27970_6_gram49_run0_eq

private def box27970_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram49_run0 0 0 3 11 (-101574657136445) false).map Grid.toRows)
private def box27970_6_gram49_left : Option (Grid 12) := box27970_6_gram49_leftRows.map Grid.ofRows
private theorem box27970_6_gram49_left_eq : splitChild? row27970Orientation.signs box27970_6_gram49_run0 0 0 3 11 (-101574657136445) false = box27970_6_gram49_left := by decide +kernel

private def box27970_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram49_run0 0 0 3 11 (-101574657136445) true).map Grid.toRows)
private def box27970_6_gram49_right : Option (Grid 12) := box27970_6_gram49_rightRows.map Grid.ofRows
private theorem box27970_6_gram49_right_eq : splitChild? row27970Orientation.signs box27970_6_gram49_run0 0 0 3 11 (-101574657136445) true = box27970_6_gram49_right := by decide +kernel

private def box27970_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram49_left.bind (run row27970Orientation.signs 27 0x31606130631063b9609861b396838063607263b170b1b7817681803161b063b961b8819360729681768161b098b391b3607270b1b031))).map Grid.toRows)
private def box27970_6_gram50_run0 : Option (Grid 12) := box27970_6_gram50_run0Rows.map Grid.ofRows
private theorem box27970_6_gram50_run0_eq : (box27970_6_gram49_left.bind (run row27970Orientation.signs 27 0x31606130631063b9609861b396838063607263b170b1b7817681803161b063b961b8819360729681768161b098b391b3607270b1b031)) = box27970_6_gram50_run0 := by decide +kernel

private theorem box27970_6_gram50_run : box27970_6_gram49_left.bind (run row27970Orientation.signs 27 0x31606130631063b9609861b396838063607263b170b1b7817681803161b063b961b8819360729681768161b098b391b3607270b1b031) = box27970_6_gram50_run0 :=
  box27970_6_gram50_run0_eq

def box27970_6_gram50 : Tree 12 := .close 27 0x31606130631063b9609861b396838063607263b170b1b7817681803161b063b961b8819360729681768161b098b391b3607270b1b031
private theorem box27970_6_gram50_checked : box27970_6_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram50_run (by decide +kernel)

private def box27970_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram49_right.bind (run row27970Orientation.signs 26 0xa563654363b16430613063b9607263b170b1b7819681768161b08193607270b1b781768161b071b498b391b381b3b45343b1b031))).map Grid.toRows)
private def box27970_6_gram51_run0 : Option (Grid 12) := box27970_6_gram51_run0Rows.map Grid.ofRows
private theorem box27970_6_gram51_run0_eq : (box27970_6_gram49_right.bind (run row27970Orientation.signs 26 0xa563654363b16430613063b9607263b170b1b7819681768161b08193607270b1b781768161b071b498b391b381b3b45343b1b031)) = box27970_6_gram51_run0 := by decide +kernel

private theorem box27970_6_gram51_run : box27970_6_gram49_right.bind (run row27970Orientation.signs 26 0xa563654363b16430613063b9607263b170b1b7819681768161b08193607270b1b781768161b071b498b391b381b3b45343b1b031) = box27970_6_gram51_run0 :=
  box27970_6_gram51_run0_eq

def box27970_6_gram51 : Tree 12 := .close 26 0xa563654363b16430613063b9607263b170b1b7819681768161b08193607270b1b781768161b071b498b391b381b3b45343b1b031
private theorem box27970_6_gram51_checked : box27970_6_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram51_run (by decide +kernel)

def box27970_6_gram49 : Tree 12 := .split 13 0xb781768161b843b7819373b1b78191b3819361b091b8b451b031 3 11 (-101574657136445) box27970_6_gram50 box27970_6_gram51
private theorem box27970_6_gram49_checked : box27970_6_gram49.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram48_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram49_run box27970_6_gram49_left_eq box27970_6_gram49_right_eq box27970_6_gram50_checked box27970_6_gram51_checked

private def box27970_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram48_right.bind (run row27970Orientation.signs 32 0x31606130631063b9968363726072768161b06072768161b073b871b4607276b170b1b78171b4b78171b4b78171b4b78161b88193b03163b991b3b04343b143b891b861b481b3b451))).map Grid.toRows)
private def box27970_6_gram52_run0 : Option (Grid 12) := box27970_6_gram52_run0Rows.map Grid.ofRows
private theorem box27970_6_gram52_run0_eq : (box27970_6_gram48_right.bind (run row27970Orientation.signs 32 0x31606130631063b9968363726072768161b06072768161b073b871b4607276b170b1b78171b4b78171b4b78171b4b78161b88193b03163b991b3b04343b143b891b861b481b3b451)) = box27970_6_gram52_run0 := by decide +kernel

private def box27970_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram52_run0.bind (run row27970Orientation.signs 4 0x31606130631063b9))).map Grid.toRows)
private def box27970_6_gram52_run32 : Option (Grid 12) := box27970_6_gram52_run32Rows.map Grid.ofRows
private theorem box27970_6_gram52_run32_eq : (box27970_6_gram52_run0.bind (run row27970Orientation.signs 4 0x31606130631063b9)) = box27970_6_gram52_run32 := by decide +kernel

private theorem box27970_6_gram52_run : box27970_6_gram48_right.bind (run row27970Orientation.signs 36 0x31606130631063b9968363726072768161b06072768161b073b871b4607276b170b1b78171b4b78171b4b78171b4b78161b88193b03163b991b3b04343b143b891b861b481b3b451) = box27970_6_gram52_run32 :=
  run_from_eq row27970Orientation.signs 32 4 0x31606130631063b9968363726072768161b06072768161b073b871b4607276b170b1b78171b4b78171b4b78171b4b78161b88193b03163b991b3b04343b143b891b861b481b3b451 box27970_6_gram52_run0_eq (box27970_6_gram52_run32_eq)

def box27970_6_gram52 : Tree 12 := .close 36 0x31606130631063b9968363726072768161b06072768161b073b871b4607276b170b1b78171b4b78171b4b78171b4b78161b88193b03163b991b3b04343b143b891b861b481b3b451
private theorem box27970_6_gram52_checked : box27970_6_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram48_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram52_run (by decide +kernel)

def box27970_6_gram48 : Tree 12 := .split 1 0x98b3 1 11 (43314563253689) box27970_6_gram49 box27970_6_gram52
private theorem box27970_6_gram48_checked : box27970_6_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram47_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram48_run box27970_6_gram48_left_eq box27970_6_gram48_right_eq box27970_6_gram49_checked box27970_6_gram52_checked

private def box27970_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram47_right.bind (run row27970Orientation.signs 6 0x437163b891b898b3ba5373b1))).map Grid.toRows)
private def box27970_6_gram53_run0 : Option (Grid 12) := box27970_6_gram53_run0Rows.map Grid.ofRows
private theorem box27970_6_gram53_run0_eq : (box27970_6_gram47_right.bind (run row27970Orientation.signs 6 0x437163b891b898b3ba5373b1)) = box27970_6_gram53_run0 := by decide +kernel

private theorem box27970_6_gram53_run : box27970_6_gram47_right.bind (run row27970Orientation.signs 6 0x437163b891b898b3ba5373b1) = box27970_6_gram53_run0 :=
  box27970_6_gram53_run0_eq

private def box27970_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram53_run0 0 0 1 11 (43314563253689) false).map Grid.toRows)
private def box27970_6_gram53_left : Option (Grid 12) := box27970_6_gram53_leftRows.map Grid.ofRows
private theorem box27970_6_gram53_left_eq : splitChild? row27970Orientation.signs box27970_6_gram53_run0 0 0 1 11 (43314563253689) false = box27970_6_gram53_left := by decide +kernel

private def box27970_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram53_run0 0 0 1 11 (43314563253689) true).map Grid.toRows)
private def box27970_6_gram53_right : Option (Grid 12) := box27970_6_gram53_rightRows.map Grid.ofRows
private theorem box27970_6_gram53_right_eq : splitChild? row27970Orientation.signs box27970_6_gram53_run0 0 0 1 11 (43314563253689) true = box27970_6_gram53_right := by decide +kernel

private def box27970_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram53_left.bind (run row27970Orientation.signs 32 0xa8b997b8a2b671b452a3a1826072b78176818271ba4161b02180b2103210a8b9a2b671b470b4a1826072b78176818271ba4161b02180b210a2b671b470b4a1826072b7817681827161b02180b210a8b9a2b671b470b46072b78176818271ba4161b02180b21071b470b4a1826072b7817681827161b0218082712180a8b9a2b671b470b4607243b1b7817681827161b0218071b470b4b78182712180b21071b4b781827121b0b21071b4b45343b180b1b781b27121b0b21061b871b48193b45343b1b781b271405121b0b210521091b381b3b45343b150b1b451b031))).map Grid.toRows)
private def box27970_6_gram54_run0 : Option (Grid 12) := box27970_6_gram54_run0Rows.map Grid.ofRows
private theorem box27970_6_gram54_run0_eq : (box27970_6_gram53_left.bind (run row27970Orientation.signs 32 0xa8b997b8a2b671b452a3a1826072b78176818271ba4161b02180b2103210a8b9a2b671b470b4a1826072b78176818271ba4161b02180b210a2b671b470b4a1826072b7817681827161b02180b210a8b9a2b671b470b46072b78176818271ba4161b02180b21071b470b4a1826072b7817681827161b0218082712180a8b9a2b671b470b4607243b1b7817681827161b0218071b470b4b78182712180b21071b4b781827121b0b21071b4b45343b180b1b781b27121b0b21061b871b48193b45343b1b781b271405121b0b210521091b381b3b45343b150b1b451b031)) = box27970_6_gram54_run0 := by decide +kernel

private def box27970_6_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram54_run0.bind (run row27970Orientation.signs 32 0xa8b997b8a2b671b452a3a1826072b78176818271ba4161b02180b2103210a8b9a2b671b470b4a1826072b78176818271ba4161b02180b210a2b671b470b4a1826072b7817681827161b02180b210a8b9a2b671b470b46072b78176818271ba4161b02180b21071b470b4a1826072b7817681827161b0218082712180a8b9a2b671b470b4607243b1b7817681827161b0218071b470b4b78182712180))).map Grid.toRows)
private def box27970_6_gram54_run32 : Option (Grid 12) := box27970_6_gram54_run32Rows.map Grid.ofRows
private theorem box27970_6_gram54_run32_eq : (box27970_6_gram54_run0.bind (run row27970Orientation.signs 32 0xa8b997b8a2b671b452a3a1826072b78176818271ba4161b02180b2103210a8b9a2b671b470b4a1826072b78176818271ba4161b02180b210a2b671b470b4a1826072b7817681827161b02180b210a8b9a2b671b470b46072b78176818271ba4161b02180b21071b470b4a1826072b7817681827161b0218082712180a8b9a2b671b470b4607243b1b7817681827161b0218071b470b4b78182712180)) = box27970_6_gram54_run32 := by decide +kernel

private def box27970_6_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram54_run32.bind (run row27970Orientation.signs 32 0xa8b997b8a2b671b452a3a1826072b78176818271ba4161b02180b2103210a8b9a2b671b470b4a1826072b78176818271ba4161b02180b210a2b671b470b4a1826072b7817681827161b02180b210a8b9a2b671b470b46072b7817681))).map Grid.toRows)
private def box27970_6_gram54_run64 : Option (Grid 12) := box27970_6_gram54_run64Rows.map Grid.ofRows
private theorem box27970_6_gram54_run64_eq : (box27970_6_gram54_run32.bind (run row27970Orientation.signs 32 0xa8b997b8a2b671b452a3a1826072b78176818271ba4161b02180b2103210a8b9a2b671b470b4a1826072b78176818271ba4161b02180b210a2b671b470b4a1826072b7817681827161b02180b210a8b9a2b671b470b46072b7817681)) = box27970_6_gram54_run64 := by decide +kernel

private def box27970_6_gram54_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram54_run64.bind (run row27970Orientation.signs 14 0xa8b997b8a2b671b452a3a1826072b78176818271ba4161b02180b210))).map Grid.toRows)
private def box27970_6_gram54_run96 : Option (Grid 12) := box27970_6_gram54_run96Rows.map Grid.ofRows
private theorem box27970_6_gram54_run96_eq : (box27970_6_gram54_run64.bind (run row27970Orientation.signs 14 0xa8b997b8a2b671b452a3a1826072b78176818271ba4161b02180b210)) = box27970_6_gram54_run96 := by decide +kernel

private theorem box27970_6_gram54_run : box27970_6_gram53_left.bind (run row27970Orientation.signs 110 0xa8b997b8a2b671b452a3a1826072b78176818271ba4161b02180b2103210a8b9a2b671b470b4a1826072b78176818271ba4161b02180b210a2b671b470b4a1826072b7817681827161b02180b210a8b9a2b671b470b46072b78176818271ba4161b02180b21071b470b4a1826072b7817681827161b0218082712180a8b9a2b671b470b4607243b1b7817681827161b0218071b470b4b78182712180b21071b4b781827121b0b21071b4b45343b180b1b781b27121b0b21061b871b48193b45343b1b781b271405121b0b210521091b381b3b45343b150b1b451b031) = box27970_6_gram54_run96 :=
  run_from_eq row27970Orientation.signs 32 78 0xa8b997b8a2b671b452a3a1826072b78176818271ba4161b02180b2103210a8b9a2b671b470b4a1826072b78176818271ba4161b02180b210a2b671b470b4a1826072b7817681827161b02180b210a8b9a2b671b470b46072b78176818271ba4161b02180b21071b470b4a1826072b7817681827161b0218082712180a8b9a2b671b470b4607243b1b7817681827161b0218071b470b4b78182712180b21071b4b781827121b0b21071b4b45343b180b1b781b27121b0b21061b871b48193b45343b1b781b271405121b0b210521091b381b3b45343b150b1b451b031 box27970_6_gram54_run0_eq (run_from_eq row27970Orientation.signs 32 46 0xa8b997b8a2b671b452a3a1826072b78176818271ba4161b02180b2103210a8b9a2b671b470b4a1826072b78176818271ba4161b02180b210a2b671b470b4a1826072b7817681827161b02180b210a8b9a2b671b470b46072b78176818271ba4161b02180b21071b470b4a1826072b7817681827161b0218082712180a8b9a2b671b470b4607243b1b7817681827161b0218071b470b4b78182712180 box27970_6_gram54_run32_eq (run_from_eq row27970Orientation.signs 32 14 0xa8b997b8a2b671b452a3a1826072b78176818271ba4161b02180b2103210a8b9a2b671b470b4a1826072b78176818271ba4161b02180b210a2b671b470b4a1826072b7817681827161b02180b210a8b9a2b671b470b46072b7817681 box27970_6_gram54_run64_eq (box27970_6_gram54_run96_eq)))

private def box27970_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram54_run96 0 0 3 11 (-78285928836312) false).map Grid.toRows)
private def box27970_6_gram54_left : Option (Grid 12) := box27970_6_gram54_leftRows.map Grid.ofRows
private theorem box27970_6_gram54_left_eq : splitChild? row27970Orientation.signs box27970_6_gram54_run96 0 0 3 11 (-78285928836312) false = box27970_6_gram54_left := by decide +kernel

private def box27970_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram54_run96 0 0 3 11 (-78285928836312) true).map Grid.toRows)
private def box27970_6_gram54_right : Option (Grid 12) := box27970_6_gram54_rightRows.map Grid.ofRows
private theorem box27970_6_gram54_right_eq : splitChild? row27970Orientation.signs box27970_6_gram54_run96 0 0 3 11 (-78285928836312) true = box27970_6_gram54_right := by decide +kernel

private def box27970_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram54_left.bind (run row27970Orientation.signs 32 0xa09696a490a460a496b394b364b340a3b453a0439043a082607263b143b180b170b1b7817681827194a09680a340643021303210a8b963b932b9a2b6b2a692a671b494b38193a09396839283b453ba43a2436182a08260826372a072607276b143b132b180b170b1b7817681a281b27182714251ba41903161b02180b2103210a8b973b8a2b6a79575b471b498b391b381b361b380b352a39783ba53b453a182607273b132b170b1b7817681b2718271ba41b031752161b02180b2103210))).map Grid.toRows)
private def box27970_6_gram55_run0 : Option (Grid 12) := box27970_6_gram55_run0Rows.map Grid.ofRows
private theorem box27970_6_gram55_run0_eq : (box27970_6_gram54_left.bind (run row27970Orientation.signs 32 0xa09696a490a460a496b394b364b340a3b453a0439043a082607263b143b180b170b1b7817681827194a09680a340643021303210a8b963b932b9a2b6b2a692a671b494b38193a09396839283b453ba43a2436182a08260826372a072607276b143b132b180b170b1b7817681a281b27182714251ba41903161b02180b2103210a8b973b8a2b6a79575b471b498b391b381b361b380b352a39783ba53b453a182607273b132b170b1b7817681b2718271ba41b031752161b02180b2103210)) = box27970_6_gram55_run0 := by decide +kernel

private def box27970_6_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram55_run0.bind (run row27970Orientation.signs 32 0xa09696a490a460a496b394b364b340a3b453a0439043a082607263b143b180b170b1b7817681827194a09680a340643021303210a8b963b932b9a2b6b2a692a671b494b38193a09396839283b453ba43a2436182a08260826372a072607276b143b132b180b170b1b7817681a281b27182714251ba41903161b02180b210))).map Grid.toRows)
private def box27970_6_gram55_run32 : Option (Grid 12) := box27970_6_gram55_run32Rows.map Grid.ofRows
private theorem box27970_6_gram55_run32_eq : (box27970_6_gram55_run0.bind (run row27970Orientation.signs 32 0xa09696a490a460a496b394b364b340a3b453a0439043a082607263b143b180b170b1b7817681827194a09680a340643021303210a8b963b932b9a2b6b2a692a671b494b38193a09396839283b453ba43a2436182a08260826372a072607276b143b132b180b170b1b7817681a281b27182714251ba41903161b02180b210)) = box27970_6_gram55_run32 := by decide +kernel

private def box27970_6_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram55_run32.bind (run row27970Orientation.signs 31 0xa09696a490a460a496b394b364b340a3b453a0439043a082607263b143b180b170b1b7817681827194a09680a340643021303210a8b963b932b9a2b6b2a6))).map Grid.toRows)
private def box27970_6_gram55_run64 : Option (Grid 12) := box27970_6_gram55_run64Rows.map Grid.ofRows
private theorem box27970_6_gram55_run64_eq : (box27970_6_gram55_run32.bind (run row27970Orientation.signs 31 0xa09696a490a460a496b394b364b340a3b453a0439043a082607263b143b180b170b1b7817681827194a09680a340643021303210a8b963b932b9a2b6b2a6)) = box27970_6_gram55_run64 := by decide +kernel

private theorem box27970_6_gram55_run : box27970_6_gram54_left.bind (run row27970Orientation.signs 95 0xa09696a490a460a496b394b364b340a3b453a0439043a082607263b143b180b170b1b7817681827194a09680a340643021303210a8b963b932b9a2b6b2a692a671b494b38193a09396839283b453ba43a2436182a08260826372a072607276b143b132b180b170b1b7817681a281b27182714251ba41903161b02180b2103210a8b973b8a2b6a79575b471b498b391b381b361b380b352a39783ba53b453a182607273b132b170b1b7817681b2718271ba41b031752161b02180b2103210) = box27970_6_gram55_run64 :=
  run_from_eq row27970Orientation.signs 32 63 0xa09696a490a460a496b394b364b340a3b453a0439043a082607263b143b180b170b1b7817681827194a09680a340643021303210a8b963b932b9a2b6b2a692a671b494b38193a09396839283b453ba43a2436182a08260826372a072607276b143b132b180b170b1b7817681a281b27182714251ba41903161b02180b2103210a8b973b8a2b6a79575b471b498b391b381b361b380b352a39783ba53b453a182607273b132b170b1b7817681b2718271ba41b031752161b02180b2103210 box27970_6_gram55_run0_eq (run_from_eq row27970Orientation.signs 32 31 0xa09696a490a460a496b394b364b340a3b453a0439043a082607263b143b180b170b1b7817681827194a09680a340643021303210a8b963b932b9a2b6b2a692a671b494b38193a09396839283b453ba43a2436182a08260826372a072607276b143b132b180b170b1b7817681a281b27182714251ba41903161b02180b210 box27970_6_gram55_run32_eq (box27970_6_gram55_run64_eq))

def box27970_6_gram55 : Tree 12 := .close 95 0xa09696a490a460a496b394b364b340a3b453a0439043a082607263b143b180b170b1b7817681827194a09680a340643021303210a8b963b932b9a2b6b2a692a671b494b38193a09396839283b453ba43a2436182a08260826372a072607276b143b132b180b170b1b7817681a281b27182714251ba41903161b02180b2103210a8b973b8a2b6a79575b471b498b391b381b361b380b352a39783ba53b453a182607273b132b170b1b7817681b2718271ba41b031752161b02180b2103210
private theorem box27970_6_gram55_checked : box27970_6_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram55_run (by decide +kernel)

private def box27970_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram54_right.bind (run row27970Orientation.signs 25 0xa04343a2a382a082a072a862a28182714251a8212130a8b9a2b671b498b381b380b3ba53b45353b143b132b1b271b231b031))).map Grid.toRows)
private def box27970_6_gram56_run0 : Option (Grid 12) := box27970_6_gram56_run0Rows.map Grid.ofRows
private theorem box27970_6_gram56_run0_eq : (box27970_6_gram54_right.bind (run row27970Orientation.signs 25 0xa04343a2a382a082a072a862a28182714251a8212130a8b9a2b671b498b381b380b3ba53b45353b143b132b1b271b231b031)) = box27970_6_gram56_run0 := by decide +kernel

private theorem box27970_6_gram56_run : box27970_6_gram54_right.bind (run row27970Orientation.signs 25 0xa04343a2a382a082a072a862a28182714251a8212130a8b9a2b671b498b381b380b3ba53b45353b143b132b1b271b231b031) = box27970_6_gram56_run0 :=
  box27970_6_gram56_run0_eq

def box27970_6_gram56 : Tree 12 := .close 25 0xa04343a2a382a082a072a862a28182714251a8212130a8b9a2b671b498b381b380b3ba53b45353b143b132b1b271b231b031
private theorem box27970_6_gram56_checked : box27970_6_gram56.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram56_run (by decide +kernel)

def box27970_6_gram54 : Tree 12 := .split 110 0xa8b997b8a2b671b452a3a1826072b78176818271ba4161b02180b2103210a8b9a2b671b470b4a1826072b78176818271ba4161b02180b210a2b671b470b4a1826072b7817681827161b02180b210a8b9a2b671b470b46072b78176818271ba4161b02180b21071b470b4a1826072b7817681827161b0218082712180a8b9a2b671b470b4607243b1b7817681827161b0218071b470b4b78182712180b21071b4b781827121b0b21071b4b45343b180b1b781b27121b0b21061b871b48193b45343b1b781b271405121b0b210521091b381b3b45343b150b1b451b031 3 11 (-78285928836312) box27970_6_gram55 box27970_6_gram56
private theorem box27970_6_gram54_checked : box27970_6_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram53_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram54_run box27970_6_gram54_left_eq box27970_6_gram54_right_eq box27970_6_gram55_checked box27970_6_gram56_checked

private def box27970_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram53_right.bind (run row27970Orientation.signs 32 0x321032b9b2a692a621b5527452a396839283a253637276b142b132b17681827152b061b021b03210a2b6b2a6a253607275b1527121b03210a3b9b2a6a253ba437681527161b021b03210a3b9b2a671b4a253ba43607275b170b1b7817681527161b021b03210a3b9b2a6a253ba4352712180a3b971b4ba43607275b1b7817681827161b0a3b971b4ba43607270b1b781768161b0a3b971b4ba43b781a3b971b4ba4380b1b7813210a3b961b88193ba4321b0b2105210a3b973b875b4b27491b3ba4353b143b150b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram57_run0 : Option (Grid 12) := box27970_6_gram57_run0Rows.map Grid.ofRows
private theorem box27970_6_gram57_run0_eq : (box27970_6_gram53_right.bind (run row27970Orientation.signs 32 0x321032b9b2a692a621b5527452a396839283a253637276b142b132b17681827152b061b021b03210a2b6b2a6a253607275b1527121b03210a3b9b2a6a253ba437681527161b021b03210a3b9b2a671b4a253ba43607275b170b1b7817681527161b021b03210a3b9b2a6a253ba4352712180a3b971b4ba43607275b1b7817681827161b0a3b971b4ba43607270b1b781768161b0a3b971b4ba43b781a3b971b4ba4380b1b7813210a3b961b88193ba4321b0b2105210a3b973b875b4b27491b3ba4353b143b150b1b781b451b031)) = box27970_6_gram57_run0 := by decide +kernel

private def box27970_6_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram57_run0.bind (run row27970Orientation.signs 32 0x321032b9b2a692a621b5527452a396839283a253637276b142b132b17681827152b061b021b03210a2b6b2a6a253607275b1527121b03210a3b9b2a6a253ba437681527161b021b03210a3b9b2a671b4a253ba43607275b170b1b7817681527161b021b03210a3b9b2a6a253ba4352712180a3b971b4ba43607275b1b7817681827161b0a3b971b4ba43607270b1))).map Grid.toRows)
private def box27970_6_gram57_run32 : Option (Grid 12) := box27970_6_gram57_run32Rows.map Grid.ofRows
private theorem box27970_6_gram57_run32_eq : (box27970_6_gram57_run0.bind (run row27970Orientation.signs 32 0x321032b9b2a692a621b5527452a396839283a253637276b142b132b17681827152b061b021b03210a2b6b2a6a253607275b1527121b03210a3b9b2a6a253ba437681527161b021b03210a3b9b2a671b4a253ba43607275b170b1b7817681527161b021b03210a3b9b2a6a253ba4352712180a3b971b4ba43607275b1b7817681827161b0a3b971b4ba43607270b1)) = box27970_6_gram57_run32 := by decide +kernel

private def box27970_6_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram57_run32.bind (run row27970Orientation.signs 32 0x321032b9b2a692a621b5527452a396839283a253637276b142b132b17681827152b061b021b03210a2b6b2a6a253607275b1527121b03210a3b9b2a6a253ba437681527161b021b03210a3b9b2a6))).map Grid.toRows)
private def box27970_6_gram57_run64 : Option (Grid 12) := box27970_6_gram57_run64Rows.map Grid.ofRows
private theorem box27970_6_gram57_run64_eq : (box27970_6_gram57_run32.bind (run row27970Orientation.signs 32 0x321032b9b2a692a621b5527452a396839283a253637276b142b132b17681827152b061b021b03210a2b6b2a6a253607275b1527121b03210a3b9b2a6a253ba437681527161b021b03210a3b9b2a6)) = box27970_6_gram57_run64 := by decide +kernel

private def box27970_6_gram57_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram57_run64.bind (run row27970Orientation.signs 7 0x321032b9b2a692a621b5527452a3))).map Grid.toRows)
private def box27970_6_gram57_run96 : Option (Grid 12) := box27970_6_gram57_run96Rows.map Grid.ofRows
private theorem box27970_6_gram57_run96_eq : (box27970_6_gram57_run64.bind (run row27970Orientation.signs 7 0x321032b9b2a692a621b5527452a3)) = box27970_6_gram57_run96 := by decide +kernel

private theorem box27970_6_gram57_run : box27970_6_gram53_right.bind (run row27970Orientation.signs 103 0x321032b9b2a692a621b5527452a396839283a253637276b142b132b17681827152b061b021b03210a2b6b2a6a253607275b1527121b03210a3b9b2a6a253ba437681527161b021b03210a3b9b2a671b4a253ba43607275b170b1b7817681527161b021b03210a3b9b2a6a253ba4352712180a3b971b4ba43607275b1b7817681827161b0a3b971b4ba43607270b1b781768161b0a3b971b4ba43b781a3b971b4ba4380b1b7813210a3b961b88193ba4321b0b2105210a3b973b875b4b27491b3ba4353b143b150b1b781b451b031) = box27970_6_gram57_run96 :=
  run_from_eq row27970Orientation.signs 32 71 0x321032b9b2a692a621b5527452a396839283a253637276b142b132b17681827152b061b021b03210a2b6b2a6a253607275b1527121b03210a3b9b2a6a253ba437681527161b021b03210a3b9b2a671b4a253ba43607275b170b1b7817681527161b021b03210a3b9b2a6a253ba4352712180a3b971b4ba43607275b1b7817681827161b0a3b971b4ba43607270b1b781768161b0a3b971b4ba43b781a3b971b4ba4380b1b7813210a3b961b88193ba4321b0b2105210a3b973b875b4b27491b3ba4353b143b150b1b781b451b031 box27970_6_gram57_run0_eq (run_from_eq row27970Orientation.signs 32 39 0x321032b9b2a692a621b5527452a396839283a253637276b142b132b17681827152b061b021b03210a2b6b2a6a253607275b1527121b03210a3b9b2a6a253ba437681527161b021b03210a3b9b2a671b4a253ba43607275b170b1b7817681527161b021b03210a3b9b2a6a253ba4352712180a3b971b4ba43607275b1b7817681827161b0a3b971b4ba43607270b1 box27970_6_gram57_run32_eq (run_from_eq row27970Orientation.signs 32 7 0x321032b9b2a692a621b5527452a396839283a253637276b142b132b17681827152b061b021b03210a2b6b2a6a253607275b1527121b03210a3b9b2a6a253ba437681527161b021b03210a3b9b2a6 box27970_6_gram57_run64_eq (box27970_6_gram57_run96_eq)))

def box27970_6_gram57 : Tree 12 := .close 103 0x321032b9b2a692a621b5527452a396839283a253637276b142b132b17681827152b061b021b03210a2b6b2a6a253607275b1527121b03210a3b9b2a6a253ba437681527161b021b03210a3b9b2a671b4a253ba43607275b170b1b7817681527161b021b03210a3b9b2a6a253ba4352712180a3b971b4ba43607275b1b7817681827161b0a3b971b4ba43607270b1b781768161b0a3b971b4ba43b781a3b971b4ba4380b1b7813210a3b961b88193ba4321b0b2105210a3b973b875b4b27491b3ba4353b143b150b1b781b451b031
private theorem box27970_6_gram57_checked : box27970_6_gram57.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram53_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram57_run (by decide +kernel)

def box27970_6_gram53 : Tree 12 := .split 6 0x437163b891b898b3ba5373b1 1 11 (43314563253689) box27970_6_gram54 box27970_6_gram57
private theorem box27970_6_gram53_checked : box27970_6_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram47_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram53_run box27970_6_gram53_left_eq box27970_6_gram53_right_eq box27970_6_gram54_checked box27970_6_gram57_checked

def box27970_6_gram47 : Tree 12 := .split 1 0xb781 3 11 (-89930292986378) box27970_6_gram48 box27970_6_gram53
theorem box27970_6_gram47_checked : box27970_6_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram46_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram47_run box27970_6_gram47_left_eq box27970_6_gram47_right_eq box27970_6_gram48_checked box27970_6_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
