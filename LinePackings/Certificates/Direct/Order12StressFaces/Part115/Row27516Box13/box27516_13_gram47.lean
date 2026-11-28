module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.Bounds

/-! # Gram checks for row 27516 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_13_gram47_run : box27516_13_gram17_right.bind (run row27516Orientation.signs 0 0x0) = box27516_13_gram17_right :=
  run_from_zero row27516Orientation.signs 0 box27516_13_gram17_right

private def box27516_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram17_right 0 0 1 9 (92805343770032) false).map Grid.toRows)
private def box27516_13_gram47_left : Option (Grid 12) := box27516_13_gram47_leftRows.map Grid.ofRows
private theorem box27516_13_gram47_left_eq : splitChild? row27516Orientation.signs box27516_13_gram17_right 0 0 1 9 (92805343770032) false = box27516_13_gram47_left := by decide +kernel

private def box27516_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram17_right 0 0 1 9 (92805343770032) true).map Grid.toRows)
private def box27516_13_gram47_right : Option (Grid 12) := box27516_13_gram47_rightRows.map Grid.ofRows
private theorem box27516_13_gram47_right_eq : splitChild? row27516Orientation.signs box27516_13_gram17_right 0 0 1 9 (92805343770032) true = box27516_13_gram47_right := by decide +kernel

private def box27516_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram47_left.bind (run row27516Orientation.signs 17 0x61959165956165909650651060945061605140316094659143915091409196419041))).map Grid.toRows)
private def box27516_13_gram48_run0 : Option (Grid 12) := box27516_13_gram48_run0Rows.map Grid.ofRows
private theorem box27516_13_gram48_run0_eq : (box27516_13_gram47_left.bind (run row27516Orientation.signs 17 0x61959165956165909650651060945061605140316094659143915091409196419041)) = box27516_13_gram48_run0 := by decide +kernel

private theorem box27516_13_gram48_run : box27516_13_gram47_left.bind (run row27516Orientation.signs 17 0x61959165956165909650651060945061605140316094659143915091409196419041) = box27516_13_gram48_run0 :=
  box27516_13_gram48_run0_eq

def box27516_13_gram48 : Tree 12 := .close 17 0x61959165956165909650651060945061605140316094659143915091409196419041
private theorem box27516_13_gram48_checked : box27516_13_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box27516_13_gram48_run (by decide +kernel)

private def box27516_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram47_right.bind (run row27516Orientation.signs 8 0x4031709460948193a08396b143919031))).map Grid.toRows)
private def box27516_13_gram49_run0 : Option (Grid 12) := box27516_13_gram49_run0Rows.map Grid.ofRows
private theorem box27516_13_gram49_run0_eq : (box27516_13_gram47_right.bind (run row27516Orientation.signs 8 0x4031709460948193a08396b143919031)) = box27516_13_gram49_run0 := by decide +kernel

private theorem box27516_13_gram49_run : box27516_13_gram47_right.bind (run row27516Orientation.signs 8 0x4031709460948193a08396b143919031) = box27516_13_gram49_run0 :=
  box27516_13_gram49_run0_eq

private def box27516_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram49_run0 0 0 5 9 (-46972862038091) false).map Grid.toRows)
private def box27516_13_gram49_left : Option (Grid 12) := box27516_13_gram49_leftRows.map Grid.ofRows
private theorem box27516_13_gram49_left_eq : splitChild? row27516Orientation.signs box27516_13_gram49_run0 0 0 5 9 (-46972862038091) false = box27516_13_gram49_left := by decide +kernel

private def box27516_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram49_run0 0 0 5 9 (-46972862038091) true).map Grid.toRows)
private def box27516_13_gram49_right : Option (Grid 12) := box27516_13_gram49_rightRows.map Grid.ofRows
private theorem box27516_13_gram49_right_eq : splitChild? row27516Orientation.signs box27516_13_gram49_run0 0 0 5 9 (-46972862038091) true = box27516_13_gram49_right := by decide +kernel

private theorem box27516_13_gram50_run : box27516_13_gram49_left.bind (run row27516Orientation.signs 0 0x0) = box27516_13_gram49_left :=
  run_from_zero row27516Orientation.signs 0 box27516_13_gram49_left

private def box27516_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram49_left 0 0 1 9 (111127465677088) false).map Grid.toRows)
private def box27516_13_gram50_left : Option (Grid 12) := box27516_13_gram50_leftRows.map Grid.ofRows
private theorem box27516_13_gram50_left_eq : splitChild? row27516Orientation.signs box27516_13_gram49_left 0 0 1 9 (111127465677088) false = box27516_13_gram50_left := by decide +kernel

private def box27516_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram49_left 0 0 1 9 (111127465677088) true).map Grid.toRows)
private def box27516_13_gram50_right : Option (Grid 12) := box27516_13_gram50_rightRows.map Grid.ofRows
private theorem box27516_13_gram50_right_eq : splitChild? row27516Orientation.signs box27516_13_gram49_left 0 0 1 9 (111127465677088) true = box27516_13_gram50_right := by decide +kernel

private def box27516_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram50_left.bind (run row27516Orientation.signs 32 0x80a7a09787a5a0957095a985859370625061874185415341759071907640612075a887a56094965485937062769154918091874153414031759054907190719481937062769154914391509190317190))).map Grid.toRows)
private def box27516_13_gram51_run0 : Option (Grid 12) := box27516_13_gram51_run0Rows.map Grid.ofRows
private theorem box27516_13_gram51_run0_eq : (box27516_13_gram50_left.bind (run row27516Orientation.signs 32 0x80a7a09787a5a0957095a985859370625061874185415341759071907640612075a887a56094965485937062769154918091874153414031759054907190719481937062769154914391509190317190)) = box27516_13_gram51_run0 := by decide +kernel

private def box27516_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram51_run0.bind (run row27516Orientation.signs 8 0x80a7a09787a5a0957095a98585937062))).map Grid.toRows)
private def box27516_13_gram51_run32 : Option (Grid 12) := box27516_13_gram51_run32Rows.map Grid.ofRows
private theorem box27516_13_gram51_run32_eq : (box27516_13_gram51_run0.bind (run row27516Orientation.signs 8 0x80a7a09787a5a0957095a98585937062)) = box27516_13_gram51_run32 := by decide +kernel

private theorem box27516_13_gram51_run : box27516_13_gram50_left.bind (run row27516Orientation.signs 40 0x80a7a09787a5a0957095a985859370625061874185415341759071907640612075a887a56094965485937062769154918091874153414031759054907190719481937062769154914391509190317190) = box27516_13_gram51_run32 :=
  run_from_eq row27516Orientation.signs 32 8 0x80a7a09787a5a0957095a985859370625061874185415341759071907640612075a887a56094965485937062769154918091874153414031759054907190719481937062769154914391509190317190 box27516_13_gram51_run0_eq (box27516_13_gram51_run32_eq)

def box27516_13_gram51 : Tree 12 := .close 40 0x80a7a09787a5a0957095a985859370625061874185415341759071907640612075a887a56094965485937062769154918091874153414031759054907190719481937062769154914391509190317190
private theorem box27516_13_gram51_checked : box27516_13_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box27516_13_gram51_run (by decide +kernel)

private def box27516_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram50_right.bind (run row27516Orientation.signs 32 0x80939061806196316321602121306120321086913261963160316321216063103210639163416021216061206094964160212160612060949641602121606120609480914031819396b143919031))).map Grid.toRows)
private def box27516_13_gram52_run0 : Option (Grid 12) := box27516_13_gram52_run0Rows.map Grid.ofRows
private theorem box27516_13_gram52_run0_eq : (box27516_13_gram50_right.bind (run row27516Orientation.signs 32 0x80939061806196316321602121306120321086913261963160316321216063103210639163416021216061206094964160212160612060949641602121606120609480914031819396b143919031)) = box27516_13_gram52_run0 := by decide +kernel

private def box27516_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram52_run0.bind (run row27516Orientation.signs 7 0x8093906180619631632160212130))).map Grid.toRows)
private def box27516_13_gram52_run32 : Option (Grid 12) := box27516_13_gram52_run32Rows.map Grid.ofRows
private theorem box27516_13_gram52_run32_eq : (box27516_13_gram52_run0.bind (run row27516Orientation.signs 7 0x8093906180619631632160212130)) = box27516_13_gram52_run32 := by decide +kernel

private theorem box27516_13_gram52_run : box27516_13_gram50_right.bind (run row27516Orientation.signs 39 0x80939061806196316321602121306120321086913261963160316321216063103210639163416021216061206094964160212160612060949641602121606120609480914031819396b143919031) = box27516_13_gram52_run32 :=
  run_from_eq row27516Orientation.signs 32 7 0x80939061806196316321602121306120321086913261963160316321216063103210639163416021216061206094964160212160612060949641602121606120609480914031819396b143919031 box27516_13_gram52_run0_eq (box27516_13_gram52_run32_eq)

def box27516_13_gram52 : Tree 12 := .close 39 0x80939061806196316321602121306120321086913261963160316321216063103210639163416021216061206094964160212160612060949641602121606120609480914031819396b143919031
private theorem box27516_13_gram52_checked : box27516_13_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram52_run (by decide +kernel)

def box27516_13_gram50 : Tree 12 := .split 0 0x0 1 9 (111127465677088) box27516_13_gram51 box27516_13_gram52
private theorem box27516_13_gram50_checked : box27516_13_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram50_run box27516_13_gram50_left_eq box27516_13_gram50_right_eq box27516_13_gram51_checked box27516_13_gram52_checked

private def box27516_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram49_right.bind (run row27516Orientation.signs 11 0x706276406094968186b1549086b9b895b19585935091))).map Grid.toRows)
private def box27516_13_gram53_run0 : Option (Grid 12) := box27516_13_gram53_run0Rows.map Grid.ofRows
private theorem box27516_13_gram53_run0_eq : (box27516_13_gram49_right.bind (run row27516Orientation.signs 11 0x706276406094968186b1549086b9b895b19585935091)) = box27516_13_gram53_run0 := by decide +kernel

private theorem box27516_13_gram53_run : box27516_13_gram49_right.bind (run row27516Orientation.signs 11 0x706276406094968186b1549086b9b895b19585935091) = box27516_13_gram53_run0 :=
  box27516_13_gram53_run0_eq

private def box27516_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram53_run0 0 0 1 9 (111127465677088) false).map Grid.toRows)
private def box27516_13_gram53_left : Option (Grid 12) := box27516_13_gram53_leftRows.map Grid.ofRows
private theorem box27516_13_gram53_left_eq : splitChild? row27516Orientation.signs box27516_13_gram53_run0 0 0 1 9 (111127465677088) false = box27516_13_gram53_left := by decide +kernel

private def box27516_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram53_run0 0 0 1 9 (111127465677088) true).map Grid.toRows)
private def box27516_13_gram53_right : Option (Grid 12) := box27516_13_gram53_rightRows.map Grid.ofRows
private theorem box27516_13_gram53_right_eq : splitChild? row27516Orientation.signs box27516_13_gram53_run0 0 0 1 9 (111127465677088) true = box27516_13_gram53_right := by decide +kernel

private def box27516_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram53_left.bind (run row27516Orientation.signs 6 0x619565946194965465915491))).map Grid.toRows)
private def box27516_13_gram54_run0 : Option (Grid 12) := box27516_13_gram54_run0Rows.map Grid.ofRows
private theorem box27516_13_gram54_run0_eq : (box27516_13_gram53_left.bind (run row27516Orientation.signs 6 0x619565946194965465915491)) = box27516_13_gram54_run0 := by decide +kernel

private theorem box27516_13_gram54_run : box27516_13_gram53_left.bind (run row27516Orientation.signs 6 0x619565946194965465915491) = box27516_13_gram54_run0 :=
  box27516_13_gram54_run0_eq

def box27516_13_gram54 : Tree 12 := .close 6 0x619565946194965465915491
private theorem box27516_13_gram54_checked : box27516_13_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box27516_13_gram54_run (by decide +kernel)

private def box27516_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram53_right.bind (run row27516Orientation.signs 21 0x80a7a09787a5a095a9858593706280915341879075907640609496548193549143918091509140919031))).map Grid.toRows)
private def box27516_13_gram55_run0 : Option (Grid 12) := box27516_13_gram55_run0Rows.map Grid.ofRows
private theorem box27516_13_gram55_run0_eq : (box27516_13_gram53_right.bind (run row27516Orientation.signs 21 0x80a7a09787a5a095a9858593706280915341879075907640609496548193549143918091509140919031)) = box27516_13_gram55_run0 := by decide +kernel

private theorem box27516_13_gram55_run : box27516_13_gram53_right.bind (run row27516Orientation.signs 21 0x80a7a09787a5a095a9858593706280915341879075907640609496548193549143918091509140919031) = box27516_13_gram55_run0 :=
  box27516_13_gram55_run0_eq

def box27516_13_gram55 : Tree 12 := .close 21 0x80a7a09787a5a095a9858593706280915341879075907640609496548193549143918091509140919031
private theorem box27516_13_gram55_checked : box27516_13_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram55_run (by decide +kernel)

def box27516_13_gram53 : Tree 12 := .split 11 0x706276406094968186b1549086b9b895b19585935091 1 9 (111127465677088) box27516_13_gram54 box27516_13_gram55
private theorem box27516_13_gram53_checked : box27516_13_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box27516_13_gram53_run box27516_13_gram53_left_eq box27516_13_gram53_right_eq box27516_13_gram54_checked box27516_13_gram55_checked

def box27516_13_gram49 : Tree 12 := .split 8 0x4031709460948193a08396b143919031 5 9 (-46972862038091) box27516_13_gram50 box27516_13_gram53
private theorem box27516_13_gram49_checked : box27516_13_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box27516_13_gram49_run box27516_13_gram49_left_eq box27516_13_gram49_right_eq box27516_13_gram50_checked box27516_13_gram53_checked

def box27516_13_gram47 : Tree 12 := .split 0 0x0 1 9 (92805343770032) box27516_13_gram48 box27516_13_gram49
theorem box27516_13_gram47_checked : box27516_13_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box27516_13_gram47_run box27516_13_gram47_left_eq box27516_13_gram47_right_eq box27516_13_gram48_checked box27516_13_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
