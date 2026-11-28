module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box06.Bounds

/-! # Gram checks for row 27758 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_6_gram54_run : box27758_6_gram22_right.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram22_right :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram22_right

private def box27758_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram22_right 0 0 4 6 (-69984104083916) false).map Grid.toRows)
private def box27758_6_gram54_left : Option (Grid 12) := box27758_6_gram54_leftRows.map Grid.ofRows
private theorem box27758_6_gram54_left_eq : splitChild? row27758Orientation.signs box27758_6_gram22_right 0 0 4 6 (-69984104083916) false = box27758_6_gram54_left := by decide +kernel

private def box27758_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram22_right 0 0 4 6 (-69984104083916) true).map Grid.toRows)
private def box27758_6_gram54_right : Option (Grid 12) := box27758_6_gram54_rightRows.map Grid.ofRows
private theorem box27758_6_gram54_right_eq : splitChild? row27758Orientation.signs box27758_6_gram22_right 0 0 4 6 (-69984104083916) true = box27758_6_gram54_right := by decide +kernel

private theorem box27758_6_gram55_run : box27758_6_gram54_left.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram54_left :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram54_left

private def box27758_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram54_left 0 0 1 9 (167234068039000) false).map Grid.toRows)
private def box27758_6_gram55_left : Option (Grid 12) := box27758_6_gram55_leftRows.map Grid.ofRows
private theorem box27758_6_gram55_left_eq : splitChild? row27758Orientation.signs box27758_6_gram54_left 0 0 1 9 (167234068039000) false = box27758_6_gram55_left := by decide +kernel

private def box27758_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram54_left 0 0 1 9 (167234068039000) true).map Grid.toRows)
private def box27758_6_gram55_right : Option (Grid 12) := box27758_6_gram55_rightRows.map Grid.ofRows
private theorem box27758_6_gram55_right_eq : splitChild? row27758Orientation.signs box27758_6_gram54_left 0 0 1 9 (167234068039000) true = box27758_6_gram55_right := by decide +kernel

private def box27758_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram55_left.bind (run row27758Orientation.signs 4 0x4031438181934391))).map Grid.toRows)
private def box27758_6_gram56_run0 : Option (Grid 12) := box27758_6_gram56_run0Rows.map Grid.ofRows
private theorem box27758_6_gram56_run0_eq : (box27758_6_gram55_left.bind (run row27758Orientation.signs 4 0x4031438181934391)) = box27758_6_gram56_run0 := by decide +kernel

private theorem box27758_6_gram56_run : box27758_6_gram55_left.bind (run row27758Orientation.signs 4 0x4031438181934391) = box27758_6_gram56_run0 :=
  box27758_6_gram56_run0_eq

private def box27758_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram56_run0 0 0 4 6 (-92715742484437) false).map Grid.toRows)
private def box27758_6_gram56_left : Option (Grid 12) := box27758_6_gram56_leftRows.map Grid.ofRows
private theorem box27758_6_gram56_left_eq : splitChild? row27758Orientation.signs box27758_6_gram56_run0 0 0 4 6 (-92715742484437) false = box27758_6_gram56_left := by decide +kernel

private def box27758_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram56_run0 0 0 4 6 (-92715742484437) true).map Grid.toRows)
private def box27758_6_gram56_right : Option (Grid 12) := box27758_6_gram56_rightRows.map Grid.ofRows
private theorem box27758_6_gram56_right_eq : splitChild? row27758Orientation.signs box27758_6_gram56_run0 0 0 4 6 (-92715742484437) true = box27758_6_gram56_right := by decide +kernel

private theorem box27758_6_gram57_run : box27758_6_gram56_left.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram56_left :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram56_left

private def box27758_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram56_left 0 0 1 9 (147664134814978) false).map Grid.toRows)
private def box27758_6_gram57_left : Option (Grid 12) := box27758_6_gram57_leftRows.map Grid.ofRows
private theorem box27758_6_gram57_left_eq : splitChild? row27758Orientation.signs box27758_6_gram56_left 0 0 1 9 (147664134814978) false = box27758_6_gram57_left := by decide +kernel

private def box27758_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram56_left 0 0 1 9 (147664134814978) true).map Grid.toRows)
private def box27758_6_gram57_right : Option (Grid 12) := box27758_6_gram57_rightRows.map Grid.ofRows
private theorem box27758_6_gram57_right_eq : splitChild? row27758Orientation.signs box27758_6_gram56_left 0 0 1 9 (147664134814978) true = box27758_6_gram57_right := by decide +kernel

private def box27758_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram57_left.bind (run row27758Orientation.signs 27 0x705476218490216075946094976440317621216082307620609470624381708187418031403161946094819380434391509195419031))).map Grid.toRows)
private def box27758_6_gram58_run0 : Option (Grid 12) := box27758_6_gram58_run0Rows.map Grid.ofRows
private theorem box27758_6_gram58_run0_eq : (box27758_6_gram57_left.bind (run row27758Orientation.signs 27 0x705476218490216075946094976440317621216082307620609470624381708187418031403161946094819380434391509195419031)) = box27758_6_gram58_run0 := by decide +kernel

private theorem box27758_6_gram58_run : box27758_6_gram57_left.bind (run row27758Orientation.signs 27 0x705476218490216075946094976440317621216082307620609470624381708187418031403161946094819380434391509195419031) = box27758_6_gram58_run0 :=
  box27758_6_gram58_run0_eq

private def box27758_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram58_run0 0 0 4 6 (-104081561684698) false).map Grid.toRows)
private def box27758_6_gram58_left : Option (Grid 12) := box27758_6_gram58_leftRows.map Grid.ofRows
private theorem box27758_6_gram58_left_eq : splitChild? row27758Orientation.signs box27758_6_gram58_run0 0 0 4 6 (-104081561684698) false = box27758_6_gram58_left := by decide +kernel

private def box27758_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram58_run0 0 0 4 6 (-104081561684698) true).map Grid.toRows)
private def box27758_6_gram58_right : Option (Grid 12) := box27758_6_gram58_rightRows.map Grid.ofRows
private theorem box27758_6_gram58_right_eq : splitChild? row27758Orientation.signs box27758_6_gram58_run0 0 0 4 6 (-104081561684698) true = box27758_6_gram58_right := by decide +kernel

private def box27758_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram58_left.bind (run row27758Orientation.signs 32 0x61a565746174a1828271a26182618741762175907190217021608640713097107310a16565747364a164607270629741764175417621216065947194619460949764))).map Grid.toRows)
private def box27758_6_gram59_run0 : Option (Grid 12) := box27758_6_gram59_run0Rows.map Grid.ofRows
private theorem box27758_6_gram59_run0_eq : (box27758_6_gram58_left.bind (run row27758Orientation.signs 32 0x61a565746174a1828271a26182618741762175907190217021608640713097107310a16565747364a164607270629741764175417621216065947194619460949764)) = box27758_6_gram59_run0 := by decide +kernel

private def box27758_6_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram59_run0.bind (run row27758Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27758_6_gram59_run32 : Option (Grid 12) := box27758_6_gram59_run32Rows.map Grid.ofRows
private theorem box27758_6_gram59_run32_eq : (box27758_6_gram59_run0.bind (run row27758Orientation.signs 1 0x61a5)) = box27758_6_gram59_run32 := by decide +kernel

private theorem box27758_6_gram59_run : box27758_6_gram58_left.bind (run row27758Orientation.signs 33 0x61a565746174a1828271a26182618741762175907190217021608640713097107310a16565747364a164607270629741764175417621216065947194619460949764) = box27758_6_gram59_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x61a565746174a1828271a26182618741762175907190217021608640713097107310a16565747364a164607270629741764175417621216065947194619460949764 box27758_6_gram59_run0_eq (box27758_6_gram59_run32_eq)

def box27758_6_gram59 : Tree 12 := .close 33 0x61a565746174a1828271a26182618741762175907190217021608640713097107310a16565747364a164607270629741764175417621216065947194619460949764
private theorem box27758_6_gram59_checked : box27758_6_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram58_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram59_run (by decide +kernel)

private def box27758_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram58_right.bind (run row27758Orientation.signs 13 0x6574a4618261864176212160a165759471946194609465749764))).map Grid.toRows)
private def box27758_6_gram60_run0 : Option (Grid 12) := box27758_6_gram60_run0Rows.map Grid.ofRows
private theorem box27758_6_gram60_run0_eq : (box27758_6_gram58_right.bind (run row27758Orientation.signs 13 0x6574a4618261864176212160a165759471946194609465749764)) = box27758_6_gram60_run0 := by decide +kernel

private theorem box27758_6_gram60_run : box27758_6_gram58_right.bind (run row27758Orientation.signs 13 0x6574a4618261864176212160a165759471946194609465749764) = box27758_6_gram60_run0 :=
  box27758_6_gram60_run0_eq

private def box27758_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram60_run0 0 0 1 9 (137879168202967) false).map Grid.toRows)
private def box27758_6_gram60_left : Option (Grid 12) := box27758_6_gram60_leftRows.map Grid.ofRows
private theorem box27758_6_gram60_left_eq : splitChild? row27758Orientation.signs box27758_6_gram60_run0 0 0 1 9 (137879168202967) false = box27758_6_gram60_left := by decide +kernel

private def box27758_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram60_run0 0 0 1 9 (137879168202967) true).map Grid.toRows)
private def box27758_6_gram60_right : Option (Grid 12) := box27758_6_gram60_rightRows.map Grid.ofRows
private theorem box27758_6_gram60_right_eq : splitChild? row27758Orientation.signs box27758_6_gram60_run0 0 0 1 9 (137879168202967) true = box27758_6_gram60_right := by decide +kernel

private def box27758_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram60_left.bind (run row27758Orientation.signs 30 0x50a6a085a084657450748593607270628091a461a061a841764185415341403176212160a16575946594619460947054849381934391509195419031))).map Grid.toRows)
private def box27758_6_gram61_run0 : Option (Grid 12) := box27758_6_gram61_run0Rows.map Grid.ofRows
private theorem box27758_6_gram61_run0_eq : (box27758_6_gram60_left.bind (run row27758Orientation.signs 30 0x50a6a085a084657450748593607270628091a461a061a841764185415341403176212160a16575946594619460947054849381934391509195419031)) = box27758_6_gram61_run0 := by decide +kernel

private theorem box27758_6_gram61_run : box27758_6_gram60_left.bind (run row27758Orientation.signs 30 0x50a6a085a084657450748593607270628091a461a061a841764185415341403176212160a16575946594619460947054849381934391509195419031) = box27758_6_gram61_run0 :=
  box27758_6_gram61_run0_eq

def box27758_6_gram61 : Tree 12 := .close 30 0x50a6a085a084657450748593607270628091a461a061a841764185415341403176212160a16575946594619460947054849381934391509195419031
private theorem box27758_6_gram61_checked : box27758_6_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram60_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram61_run (by decide +kernel)

private def box27758_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram60_right.bind (run row27758Orientation.signs 14 0x41a5a162a2818271826187412180a165659461948193809195419031))).map Grid.toRows)
private def box27758_6_gram62_run0 : Option (Grid 12) := box27758_6_gram62_run0Rows.map Grid.ofRows
private theorem box27758_6_gram62_run0_eq : (box27758_6_gram60_right.bind (run row27758Orientation.signs 14 0x41a5a162a2818271826187412180a165659461948193809195419031)) = box27758_6_gram62_run0 := by decide +kernel

private theorem box27758_6_gram62_run : box27758_6_gram60_right.bind (run row27758Orientation.signs 14 0x41a5a162a2818271826187412180a165659461948193809195419031) = box27758_6_gram62_run0 :=
  box27758_6_gram62_run0_eq

def box27758_6_gram62 : Tree 12 := .close 14 0x41a5a162a2818271826187412180a165659461948193809195419031
private theorem box27758_6_gram62_checked : box27758_6_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram60_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram62_run (by decide +kernel)

def box27758_6_gram60 : Tree 12 := .split 13 0x6574a4618261864176212160a165759471946194609465749764 1 9 (137879168202967) box27758_6_gram61 box27758_6_gram62
private theorem box27758_6_gram60_checked : box27758_6_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram58_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram60_run box27758_6_gram60_left_eq box27758_6_gram60_right_eq box27758_6_gram61_checked box27758_6_gram62_checked

def box27758_6_gram58 : Tree 12 := .split 27 0x705476218490216075946094976440317621216082307620609470624381708187418031403161946094819380434391509195419031 4 6 (-104081561684698) box27758_6_gram59 box27758_6_gram60
private theorem box27758_6_gram58_checked : box27758_6_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram57_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram58_run box27758_6_gram58_left_eq box27758_6_gram58_right_eq box27758_6_gram59_checked box27758_6_gram60_checked

private def box27758_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram57_right.bind (run row27758Orientation.signs 32 0x81b7b18787b5b1957594976487647164b154b59376218490b980b480b380218085bab398a895b0955084b593b193b08382618541b9802160b3988296b9849264b183b083b48042608640b3986094b984428140818490b4808230b083b07270814081874153418031849021606194609481938043439195419031))).map Grid.toRows)
private def box27758_6_gram63_run0 : Option (Grid 12) := box27758_6_gram63_run0Rows.map Grid.ofRows
private theorem box27758_6_gram63_run0_eq : (box27758_6_gram57_right.bind (run row27758Orientation.signs 32 0x81b7b18787b5b1957594976487647164b154b59376218490b980b480b380218085bab398a895b0955084b593b193b08382618541b9802160b3988296b9849264b183b083b48042608640b3986094b984428140818490b4808230b083b07270814081874153418031849021606194609481938043439195419031)) = box27758_6_gram63_run0 := by decide +kernel

private def box27758_6_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram63_run0.bind (run row27758Orientation.signs 29 0x81b7b18787b5b1957594976487647164b154b59376218490b980b480b380218085bab398a895b0955084b593b193b08382618541b9802160b398))).map Grid.toRows)
private def box27758_6_gram63_run32 : Option (Grid 12) := box27758_6_gram63_run32Rows.map Grid.ofRows
private theorem box27758_6_gram63_run32_eq : (box27758_6_gram63_run0.bind (run row27758Orientation.signs 29 0x81b7b18787b5b1957594976487647164b154b59376218490b980b480b380218085bab398a895b0955084b593b193b08382618541b9802160b398)) = box27758_6_gram63_run32 := by decide +kernel

private theorem box27758_6_gram63_run : box27758_6_gram57_right.bind (run row27758Orientation.signs 61 0x81b7b18787b5b1957594976487647164b154b59376218490b980b480b380218085bab398a895b0955084b593b193b08382618541b9802160b3988296b9849264b183b083b48042608640b3986094b984428140818490b4808230b083b07270814081874153418031849021606194609481938043439195419031) = box27758_6_gram63_run32 :=
  run_from_eq row27758Orientation.signs 32 29 0x81b7b18787b5b1957594976487647164b154b59376218490b980b480b380218085bab398a895b0955084b593b193b08382618541b9802160b3988296b9849264b183b083b48042608640b3986094b984428140818490b4808230b083b07270814081874153418031849021606194609481938043439195419031 box27758_6_gram63_run0_eq (box27758_6_gram63_run32_eq)

def box27758_6_gram63 : Tree 12 := .close 61 0x81b7b18787b5b1957594976487647164b154b59376218490b980b480b380218085bab398a895b0955084b593b193b08382618541b9802160b3988296b9849264b183b083b48042608640b3986094b984428140818490b4808230b083b07270814081874153418031849021606194609481938043439195419031
private theorem box27758_6_gram63_checked : box27758_6_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram57_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram63_run (by decide +kernel)

def box27758_6_gram57 : Tree 12 := .split 0 0x0 1 9 (147664134814978) box27758_6_gram58 box27758_6_gram63
private theorem box27758_6_gram57_checked : box27758_6_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram56_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram57_run box27758_6_gram57_left_eq box27758_6_gram57_right_eq box27758_6_gram58_checked box27758_6_gram63_checked

private theorem box27758_6_gram64_run : box27758_6_gram56_right.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram56_right :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram56_right

private def box27758_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram56_right 0 0 1 9 (147664134814978) false).map Grid.toRows)
private def box27758_6_gram64_left : Option (Grid 12) := box27758_6_gram64_leftRows.map Grid.ofRows
private theorem box27758_6_gram64_left_eq : splitChild? row27758Orientation.signs box27758_6_gram56_right 0 0 1 9 (147664134814978) false = box27758_6_gram64_left := by decide +kernel

private def box27758_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram56_right 0 0 1 9 (147664134814978) true).map Grid.toRows)
private def box27758_6_gram64_right : Option (Grid 12) := box27758_6_gram64_rightRows.map Grid.ofRows
private theorem box27758_6_gram64_right_eq : splitChild? row27758Orientation.signs box27758_6_gram56_right 0 0 1 9 (147664134814978) true = box27758_6_gram64_right := by decide +kernel

private def box27758_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram64_left.bind (run row27758Orientation.signs 11 0x70815341403182304381874180318193439180919031))).map Grid.toRows)
private def box27758_6_gram65_run0 : Option (Grid 12) := box27758_6_gram65_run0Rows.map Grid.ofRows
private theorem box27758_6_gram65_run0_eq : (box27758_6_gram64_left.bind (run row27758Orientation.signs 11 0x70815341403182304381874180318193439180919031)) = box27758_6_gram65_run0 := by decide +kernel

private theorem box27758_6_gram65_run : box27758_6_gram64_left.bind (run row27758Orientation.signs 11 0x70815341403182304381874180318193439180919031) = box27758_6_gram65_run0 :=
  box27758_6_gram65_run0_eq

private def box27758_6_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram65_run0 0 0 4 6 (-81349923284177) false).map Grid.toRows)
private def box27758_6_gram65_left : Option (Grid 12) := box27758_6_gram65_leftRows.map Grid.ofRows
private theorem box27758_6_gram65_left_eq : splitChild? row27758Orientation.signs box27758_6_gram65_run0 0 0 4 6 (-81349923284177) false = box27758_6_gram65_left := by decide +kernel

private def box27758_6_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram65_run0 0 0 4 6 (-81349923284177) true).map Grid.toRows)
private def box27758_6_gram65_right : Option (Grid 12) := box27758_6_gram65_rightRows.map Grid.ofRows
private theorem box27758_6_gram65_right_eq : splitChild? row27758Orientation.signs box27758_6_gram65_run0 0 0 4 6 (-81349923284177) true = box27758_6_gram65_right := by decide +kernel

private def box27758_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram65_left.bind (run row27758Orientation.signs 10 0x7194976482618641762121607620619470946094))).map Grid.toRows)
private def box27758_6_gram66_run0 : Option (Grid 12) := box27758_6_gram66_run0Rows.map Grid.ofRows
private theorem box27758_6_gram66_run0_eq : (box27758_6_gram65_left.bind (run row27758Orientation.signs 10 0x7194976482618641762121607620619470946094)) = box27758_6_gram66_run0 := by decide +kernel

private theorem box27758_6_gram66_run : box27758_6_gram65_left.bind (run row27758Orientation.signs 10 0x7194976482618641762121607620619470946094) = box27758_6_gram66_run0 :=
  box27758_6_gram66_run0_eq

private def box27758_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram66_run0 0 0 1 9 (137879168202967) false).map Grid.toRows)
private def box27758_6_gram66_left : Option (Grid 12) := box27758_6_gram66_leftRows.map Grid.ofRows
private theorem box27758_6_gram66_left_eq : splitChild? row27758Orientation.signs box27758_6_gram66_run0 0 0 1 9 (137879168202967) false = box27758_6_gram66_left := by decide +kernel

private def box27758_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram66_run0 0 0 1 9 (137879168202967) true).map Grid.toRows)
private def box27758_6_gram66_right : Option (Grid 12) := box27758_6_gram66_rightRows.map Grid.ofRows
private theorem box27758_6_gram66_right_eq : splitChild? row27758Orientation.signs box27758_6_gram66_run0 0 0 1 9 (137879168202967) true = box27758_6_gram66_right := by decide +kernel

private def box27758_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram66_left.bind (run row27758Orientation.signs 32 0x807287b182a1a2818271a26187412180b1a5a165b584657470548593b183a18280918271a261826153418031403176212160b398a16575946594719461946094b9848493819365434391509195419031))).map Grid.toRows)
private def box27758_6_gram67_run0 : Option (Grid 12) := box27758_6_gram67_run0Rows.map Grid.ofRows
private theorem box27758_6_gram67_run0_eq : (box27758_6_gram66_left.bind (run row27758Orientation.signs 32 0x807287b182a1a2818271a26187412180b1a5a165b584657470548593b183a18280918271a261826153418031403176212160b398a16575946594719461946094b9848493819365434391509195419031)) = box27758_6_gram67_run0 := by decide +kernel

private def box27758_6_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram67_run0.bind (run row27758Orientation.signs 8 0x807287b182a1a2818271a26187412180))).map Grid.toRows)
private def box27758_6_gram67_run32 : Option (Grid 12) := box27758_6_gram67_run32Rows.map Grid.ofRows
private theorem box27758_6_gram67_run32_eq : (box27758_6_gram67_run0.bind (run row27758Orientation.signs 8 0x807287b182a1a2818271a26187412180)) = box27758_6_gram67_run32 := by decide +kernel

private theorem box27758_6_gram67_run : box27758_6_gram66_left.bind (run row27758Orientation.signs 40 0x807287b182a1a2818271a26187412180b1a5a165b584657470548593b183a18280918271a261826153418031403176212160b398a16575946594719461946094b9848493819365434391509195419031) = box27758_6_gram67_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0x807287b182a1a2818271a26187412180b1a5a165b584657470548593b183a18280918271a261826153418031403176212160b398a16575946594719461946094b9848493819365434391509195419031 box27758_6_gram67_run0_eq (box27758_6_gram67_run32_eq)

def box27758_6_gram67 : Tree 12 := .close 40 0x807287b182a1a2818271a26187412180b1a5a165b584657470548593b183a18280918271a261826153418031403176212160b398a16575946594719461946094b9848493819365434391509195419031
private theorem box27758_6_gram67_checked : box27758_6_gram67.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram66_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram67_run (by decide +kernel)

private def box27758_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram66_right.bind (run row27758Orientation.signs 30 0x40a550747082a462a06282a1a281428140818271a461a2618261a061874184902180a165759465946194609481938093654380434391509195419031))).map Grid.toRows)
private def box27758_6_gram68_run0 : Option (Grid 12) := box27758_6_gram68_run0Rows.map Grid.ofRows
private theorem box27758_6_gram68_run0_eq : (box27758_6_gram66_right.bind (run row27758Orientation.signs 30 0x40a550747082a462a06282a1a281428140818271a461a2618261a061874184902180a165759465946194609481938093654380434391509195419031)) = box27758_6_gram68_run0 := by decide +kernel

private theorem box27758_6_gram68_run : box27758_6_gram66_right.bind (run row27758Orientation.signs 30 0x40a550747082a462a06282a1a281428140818271a461a2618261a061874184902180a165759465946194609481938093654380434391509195419031) = box27758_6_gram68_run0 :=
  box27758_6_gram68_run0_eq

def box27758_6_gram68 : Tree 12 := .close 30 0x40a550747082a462a06282a1a281428140818271a461a2618261a061874184902180a165759465946194609481938093654380434391509195419031
private theorem box27758_6_gram68_checked : box27758_6_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram66_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram68_run (by decide +kernel)

def box27758_6_gram66 : Tree 12 := .split 10 0x7194976482618641762121607620619470946094 1 9 (137879168202967) box27758_6_gram67 box27758_6_gram68
private theorem box27758_6_gram66_checked : box27758_6_gram66.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram65_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram66_run box27758_6_gram66_left_eq box27758_6_gram66_right_eq box27758_6_gram67_checked box27758_6_gram68_checked

private def box27758_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram65_right.bind (run row27758Orientation.signs 11 0xa061a1656593a0628261864165412160639461946094))).map Grid.toRows)
private def box27758_6_gram69_run0 : Option (Grid 12) := box27758_6_gram69_run0Rows.map Grid.ofRows
private theorem box27758_6_gram69_run0_eq : (box27758_6_gram65_right.bind (run row27758Orientation.signs 11 0xa061a1656593a0628261864165412160639461946094)) = box27758_6_gram69_run0 := by decide +kernel

private theorem box27758_6_gram69_run : box27758_6_gram65_right.bind (run row27758Orientation.signs 11 0xa061a1656593a0628261864165412160639461946094) = box27758_6_gram69_run0 :=
  box27758_6_gram69_run0_eq

private def box27758_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram69_run0 0 0 1 9 (137879168202967) false).map Grid.toRows)
private def box27758_6_gram69_left : Option (Grid 12) := box27758_6_gram69_leftRows.map Grid.ofRows
private theorem box27758_6_gram69_left_eq : splitChild? row27758Orientation.signs box27758_6_gram69_run0 0 0 1 9 (137879168202967) false = box27758_6_gram69_left := by decide +kernel

private def box27758_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram69_run0 0 0 1 9 (137879168202967) true).map Grid.toRows)
private def box27758_6_gram69_right : Option (Grid 12) := box27758_6_gram69_rightRows.map Grid.ofRows
private theorem box27758_6_gram69_right_eq : splitChild? row27758Orientation.signs box27758_6_gram69_run0 0 0 1 9 (137879168202967) true = box27758_6_gram69_right := by decide +kernel

private def box27758_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram69_left.bind (run row27758Orientation.signs 23 0x50a660a5a0856094a084a061a8418541654180314031a450a495a165659461948193849143918091509195419031))).map Grid.toRows)
private def box27758_6_gram70_run0 : Option (Grid 12) := box27758_6_gram70_run0Rows.map Grid.ofRows
private theorem box27758_6_gram70_run0_eq : (box27758_6_gram69_left.bind (run row27758Orientation.signs 23 0x50a660a5a0856094a084a061a8418541654180314031a450a495a165659461948193849143918091509195419031)) = box27758_6_gram70_run0 := by decide +kernel

private theorem box27758_6_gram70_run : box27758_6_gram69_left.bind (run row27758Orientation.signs 23 0x50a660a5a0856094a084a061a8418541654180314031a450a495a165659461948193849143918091509195419031) = box27758_6_gram70_run0 :=
  box27758_6_gram70_run0_eq

def box27758_6_gram70 : Tree 12 := .close 23 0x50a660a5a0856094a084a061a8418541654180314031a450a495a165659461948193849143918091509195419031
private theorem box27758_6_gram70_checked : box27758_6_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram69_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram70_run (by decide +kernel)

private def box27758_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram69_right.bind (run row27758Orientation.signs 22 0x106361a260a2a062a2818271a2618261a06187412180a1656594639461946094819365438043439195419031))).map Grid.toRows)
private def box27758_6_gram71_run0 : Option (Grid 12) := box27758_6_gram71_run0Rows.map Grid.ofRows
private theorem box27758_6_gram71_run0_eq : (box27758_6_gram69_right.bind (run row27758Orientation.signs 22 0x106361a260a2a062a2818271a2618261a06187412180a1656594639461946094819365438043439195419031)) = box27758_6_gram71_run0 := by decide +kernel

private theorem box27758_6_gram71_run : box27758_6_gram69_right.bind (run row27758Orientation.signs 22 0x106361a260a2a062a2818271a2618261a06187412180a1656594639461946094819365438043439195419031) = box27758_6_gram71_run0 :=
  box27758_6_gram71_run0_eq

def box27758_6_gram71 : Tree 12 := .close 22 0x106361a260a2a062a2818271a2618261a06187412180a1656594639461946094819365438043439195419031
private theorem box27758_6_gram71_checked : box27758_6_gram71.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram69_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram71_run (by decide +kernel)

def box27758_6_gram69 : Tree 12 := .split 11 0xa061a1656593a0628261864165412160639461946094 1 9 (137879168202967) box27758_6_gram70 box27758_6_gram71
private theorem box27758_6_gram69_checked : box27758_6_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram65_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram69_run box27758_6_gram69_left_eq box27758_6_gram69_right_eq box27758_6_gram70_checked box27758_6_gram71_checked

def box27758_6_gram65 : Tree 12 := .split 11 0x70815341403182304381874180318193439180919031 4 6 (-81349923284177) box27758_6_gram66 box27758_6_gram69
private theorem box27758_6_gram65_checked : box27758_6_gram65.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram64_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram65_run box27758_6_gram65_left_eq box27758_6_gram65_right_eq box27758_6_gram66_checked box27758_6_gram69_checked

private def box27758_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram64_right.bind (run row27758Orientation.signs 32 0x85bab5848541a821b4802180a165659365434081a261826153418490216086408230a16563946094618460846593b0836543b07243817081408187415341803184906394619481938043439195419031))).map Grid.toRows)
private def box27758_6_gram72_run0 : Option (Grid 12) := box27758_6_gram72_run0Rows.map Grid.ofRows
private theorem box27758_6_gram72_run0_eq : (box27758_6_gram64_right.bind (run row27758Orientation.signs 32 0x85bab5848541a821b4802180a165659365434081a261826153418490216086408230a16563946094618460846593b0836543b07243817081408187415341803184906394619481938043439195419031)) = box27758_6_gram72_run0 := by decide +kernel

private def box27758_6_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram72_run0.bind (run row27758Orientation.signs 8 0x85bab5848541a821b4802180a1656593))).map Grid.toRows)
private def box27758_6_gram72_run32 : Option (Grid 12) := box27758_6_gram72_run32Rows.map Grid.ofRows
private theorem box27758_6_gram72_run32_eq : (box27758_6_gram72_run0.bind (run row27758Orientation.signs 8 0x85bab5848541a821b4802180a1656593)) = box27758_6_gram72_run32 := by decide +kernel

private theorem box27758_6_gram72_run : box27758_6_gram64_right.bind (run row27758Orientation.signs 40 0x85bab5848541a821b4802180a165659365434081a261826153418490216086408230a16563946094618460846593b0836543b07243817081408187415341803184906394619481938043439195419031) = box27758_6_gram72_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0x85bab5848541a821b4802180a165659365434081a261826153418490216086408230a16563946094618460846593b0836543b07243817081408187415341803184906394619481938043439195419031 box27758_6_gram72_run0_eq (box27758_6_gram72_run32_eq)

def box27758_6_gram72 : Tree 12 := .close 40 0x85bab5848541a821b4802180a165659365434081a261826153418490216086408230a16563946094618460846593b0836543b07243817081408187415341803184906394619481938043439195419031
private theorem box27758_6_gram72_checked : box27758_6_gram72.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram72_run (by decide +kernel)

def box27758_6_gram64 : Tree 12 := .split 0 0x0 1 9 (147664134814978) box27758_6_gram65 box27758_6_gram72
private theorem box27758_6_gram64_checked : box27758_6_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram56_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram64_run box27758_6_gram64_left_eq box27758_6_gram64_right_eq box27758_6_gram65_checked box27758_6_gram72_checked

def box27758_6_gram56 : Tree 12 := .split 4 0x4031438181934391 4 6 (-92715742484437) box27758_6_gram57 box27758_6_gram64
private theorem box27758_6_gram56_checked : box27758_6_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram55_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram56_run box27758_6_gram56_left_eq box27758_6_gram56_right_eq box27758_6_gram57_checked box27758_6_gram64_checked

private def box27758_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram55_right.bind (run row27758Orientation.signs 13 0x4381849060944081849040818031619481934391809195419031))).map Grid.toRows)
private def box27758_6_gram73_run0 : Option (Grid 12) := box27758_6_gram73_run0Rows.map Grid.ofRows
private theorem box27758_6_gram73_run0_eq : (box27758_6_gram55_right.bind (run row27758Orientation.signs 13 0x4381849060944081849040818031619481934391809195419031)) = box27758_6_gram73_run0 := by decide +kernel

private theorem box27758_6_gram73_run : box27758_6_gram55_right.bind (run row27758Orientation.signs 13 0x4381849060944081849040818031619481934391809195419031) = box27758_6_gram73_run0 :=
  box27758_6_gram73_run0_eq

private def box27758_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram73_run0 0 0 4 6 (-92715742484437) false).map Grid.toRows)
private def box27758_6_gram73_left : Option (Grid 12) := box27758_6_gram73_leftRows.map Grid.ofRows
private theorem box27758_6_gram73_left_eq : splitChild? row27758Orientation.signs box27758_6_gram73_run0 0 0 4 6 (-92715742484437) false = box27758_6_gram73_left := by decide +kernel

private def box27758_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram73_run0 0 0 4 6 (-92715742484437) true).map Grid.toRows)
private def box27758_6_gram73_right : Option (Grid 12) := box27758_6_gram73_rightRows.map Grid.ofRows
private theorem box27758_6_gram73_right_eq : splitChild? row27758Orientation.signs box27758_6_gram73_run0 0 0 4 6 (-92715742484437) true = box27758_6_gram73_right := by decide +kernel

private def box27758_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram73_left.bind (run row27758Orientation.signs 2 0x43966194))).map Grid.toRows)
private def box27758_6_gram74_run0 : Option (Grid 12) := box27758_6_gram74_run0Rows.map Grid.ofRows
private theorem box27758_6_gram74_run0_eq : (box27758_6_gram73_left.bind (run row27758Orientation.signs 2 0x43966194)) = box27758_6_gram74_run0 := by decide +kernel

private theorem box27758_6_gram74_run : box27758_6_gram73_left.bind (run row27758Orientation.signs 2 0x43966194) = box27758_6_gram74_run0 :=
  box27758_6_gram74_run0_eq

private def box27758_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram74_run0 0 0 1 9 (186804001263021) false).map Grid.toRows)
private def box27758_6_gram74_left : Option (Grid 12) := box27758_6_gram74_leftRows.map Grid.ofRows
private theorem box27758_6_gram74_left_eq : splitChild? row27758Orientation.signs box27758_6_gram74_run0 0 0 1 9 (186804001263021) false = box27758_6_gram74_left := by decide +kernel

private def box27758_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram74_run0 0 0 1 9 (186804001263021) true).map Grid.toRows)
private def box27758_6_gram74_right : Option (Grid 12) := box27758_6_gram74_rightRows.map Grid.ofRows
private theorem box27758_6_gram74_right_eq : splitChild? row27758Orientation.signs box27758_6_gram74_run0 0 0 1 9 (186804001263021) true = box27758_6_gram74_right := by decide +kernel

private def box27758_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram74_left.bind (run row27758Orientation.signs 32 0x845185bab593a821b9802180b398a165b98465434381a261826153418490b48021608640823060946184b083b07243817081408132618741803184902160a165659460946184819395419031))).map Grid.toRows)
private def box27758_6_gram75_run0 : Option (Grid 12) := box27758_6_gram75_run0Rows.map Grid.ofRows
private theorem box27758_6_gram75_run0_eq : (box27758_6_gram74_left.bind (run row27758Orientation.signs 32 0x845185bab593a821b9802180b398a165b98465434381a261826153418490b48021608640823060946184b083b07243817081408132618741803184902160a165659460946184819395419031)) = box27758_6_gram75_run0 := by decide +kernel

private def box27758_6_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram75_run0.bind (run row27758Orientation.signs 6 0x845185bab593a821b9802180))).map Grid.toRows)
private def box27758_6_gram75_run32 : Option (Grid 12) := box27758_6_gram75_run32Rows.map Grid.ofRows
private theorem box27758_6_gram75_run32_eq : (box27758_6_gram75_run0.bind (run row27758Orientation.signs 6 0x845185bab593a821b9802180)) = box27758_6_gram75_run32 := by decide +kernel

private theorem box27758_6_gram75_run : box27758_6_gram74_left.bind (run row27758Orientation.signs 38 0x845185bab593a821b9802180b398a165b98465434381a261826153418490b48021608640823060946184b083b07243817081408132618741803184902160a165659460946184819395419031) = box27758_6_gram75_run32 :=
  run_from_eq row27758Orientation.signs 32 6 0x845185bab593a821b9802180b398a165b98465434381a261826153418490b48021608640823060946184b083b07243817081408132618741803184902160a165659460946184819395419031 box27758_6_gram75_run0_eq (box27758_6_gram75_run32_eq)

def box27758_6_gram75 : Tree 12 := .close 38 0x845185bab593a821b9802180b398a165b98465434381a261826153418490b48021608640823060946184b083b07243817081408132618741803184902160a165659460946184819395419031
private theorem box27758_6_gram75_checked : box27758_6_gram75.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram74_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram75_run (by decide +kernel)

private def box27758_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram74_right.bind (run row27758Orientation.signs 32 0x82a18271a261218087baa7b861a5a1656593a182a861a7618761a261826187415341a8217621218086404396a165639460946184659343814081a2618261534180318490216086408230a1656594619460946184608481938093439195419031))).map Grid.toRows)
private def box27758_6_gram76_run0 : Option (Grid 12) := box27758_6_gram76_run0Rows.map Grid.ofRows
private theorem box27758_6_gram76_run0_eq : (box27758_6_gram74_right.bind (run row27758Orientation.signs 32 0x82a18271a261218087baa7b861a5a1656593a182a861a7618761a261826187415341a8217621218086404396a165639460946184659343814081a2618261534180318490216086408230a1656594619460946184608481938093439195419031)) = box27758_6_gram76_run0 := by decide +kernel

private def box27758_6_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram76_run0.bind (run row27758Orientation.signs 16 0x82a18271a261218087baa7b861a5a1656593a182a861a7618761a26182618741))).map Grid.toRows)
private def box27758_6_gram76_run32 : Option (Grid 12) := box27758_6_gram76_run32Rows.map Grid.ofRows
private theorem box27758_6_gram76_run32_eq : (box27758_6_gram76_run0.bind (run row27758Orientation.signs 16 0x82a18271a261218087baa7b861a5a1656593a182a861a7618761a26182618741)) = box27758_6_gram76_run32 := by decide +kernel

private theorem box27758_6_gram76_run : box27758_6_gram74_right.bind (run row27758Orientation.signs 48 0x82a18271a261218087baa7b861a5a1656593a182a861a7618761a261826187415341a8217621218086404396a165639460946184659343814081a2618261534180318490216086408230a1656594619460946184608481938093439195419031) = box27758_6_gram76_run32 :=
  run_from_eq row27758Orientation.signs 32 16 0x82a18271a261218087baa7b861a5a1656593a182a861a7618761a261826187415341a8217621218086404396a165639460946184659343814081a2618261534180318490216086408230a1656594619460946184608481938093439195419031 box27758_6_gram76_run0_eq (box27758_6_gram76_run32_eq)

def box27758_6_gram76 : Tree 12 := .close 48 0x82a18271a261218087baa7b861a5a1656593a182a861a7618761a261826187415341a8217621218086404396a165639460946184659343814081a2618261534180318490216086408230a1656594619460946184608481938093439195419031
private theorem box27758_6_gram76_checked : box27758_6_gram76.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram74_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram76_run (by decide +kernel)

def box27758_6_gram74 : Tree 12 := .split 2 0x43966194 1 9 (186804001263021) box27758_6_gram75 box27758_6_gram76
private theorem box27758_6_gram74_checked : box27758_6_gram74.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram73_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram74_run box27758_6_gram74_left_eq box27758_6_gram74_right_eq box27758_6_gram75_checked box27758_6_gram76_checked

private def box27758_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram73_right.bind (run row27758Orientation.signs 32 0xa36563a4a38465a3a453a460a398a98686a5a365a084a963a861a361a061a4515341a821a3212180321085a6a3964396a986a186a165639485936593a261826165415341a821216043968296a16563946184608492646593925342814361a26182615261a351654153414260216086404396a1656394619460946184608465438640))).map Grid.toRows)
private def box27758_6_gram77_run0 : Option (Grid 12) := box27758_6_gram77_run0Rows.map Grid.ofRows
private theorem box27758_6_gram77_run0_eq : (box27758_6_gram73_right.bind (run row27758Orientation.signs 32 0xa36563a4a38465a3a453a460a398a98686a5a365a084a963a861a361a061a4515341a821a3212180321085a6a3964396a986a186a165639485936593a261826165415341a821216043968296a16563946184608492646593925342814361a26182615261a351654153414260216086404396a1656394619460946184608465438640)) = box27758_6_gram77_run0 := by decide +kernel

private def box27758_6_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram77_run0.bind (run row27758Orientation.signs 32 0xa36563a4a38465a3a453a460a398a98686a5a365a084a963a861a361a061a4515341a821a3212180321085a6a3964396a986a186a165639485936593a26182616541))).map Grid.toRows)
private def box27758_6_gram77_run32 : Option (Grid 12) := box27758_6_gram77_run32Rows.map Grid.ofRows
private theorem box27758_6_gram77_run32_eq : (box27758_6_gram77_run0.bind (run row27758Orientation.signs 32 0xa36563a4a38465a3a453a460a398a98686a5a365a084a963a861a361a061a4515341a821a3212180321085a6a3964396a986a186a165639485936593a26182616541)) = box27758_6_gram77_run32 := by decide +kernel

private def box27758_6_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram77_run32.bind (run row27758Orientation.signs 1 0xa365))).map Grid.toRows)
private def box27758_6_gram77_run64 : Option (Grid 12) := box27758_6_gram77_run64Rows.map Grid.ofRows
private theorem box27758_6_gram77_run64_eq : (box27758_6_gram77_run32.bind (run row27758Orientation.signs 1 0xa365)) = box27758_6_gram77_run64 := by decide +kernel

private theorem box27758_6_gram77_run : box27758_6_gram73_right.bind (run row27758Orientation.signs 65 0xa36563a4a38465a3a453a460a398a98686a5a365a084a963a861a361a061a4515341a821a3212180321085a6a3964396a986a186a165639485936593a261826165415341a821216043968296a16563946184608492646593925342814361a26182615261a351654153414260216086404396a1656394619460946184608465438640) = box27758_6_gram77_run64 :=
  run_from_eq row27758Orientation.signs 32 33 0xa36563a4a38465a3a453a460a398a98686a5a365a084a963a861a361a061a4515341a821a3212180321085a6a3964396a986a186a165639485936593a261826165415341a821216043968296a16563946184608492646593925342814361a26182615261a351654153414260216086404396a1656394619460946184608465438640 box27758_6_gram77_run0_eq (run_from_eq row27758Orientation.signs 32 1 0xa36563a4a38465a3a453a460a398a98686a5a365a084a963a861a361a061a4515341a821a3212180321085a6a3964396a986a186a165639485936593a26182616541 box27758_6_gram77_run32_eq (box27758_6_gram77_run64_eq))

def box27758_6_gram77 : Tree 12 := .close 65 0xa36563a4a38465a3a453a460a398a98686a5a365a084a963a861a361a061a4515341a821a3212180321085a6a3964396a986a186a165639485936593a261826165415341a821216043968296a16563946184608492646593925342814361a26182615261a351654153414260216086404396a1656394619460946184608465438640
private theorem box27758_6_gram77_checked : box27758_6_gram77.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram73_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram77_run (by decide +kernel)

def box27758_6_gram73 : Tree 12 := .split 13 0x4381849060944081849040818031619481934391809195419031 4 6 (-92715742484437) box27758_6_gram74 box27758_6_gram77
private theorem box27758_6_gram73_checked : box27758_6_gram73.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram55_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram73_run box27758_6_gram73_left_eq box27758_6_gram73_right_eq box27758_6_gram74_checked box27758_6_gram77_checked

def box27758_6_gram55 : Tree 12 := .split 0 0x0 1 9 (167234068039000) box27758_6_gram56 box27758_6_gram73
private theorem box27758_6_gram55_checked : box27758_6_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram54_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram55_run box27758_6_gram55_left_eq box27758_6_gram55_right_eq box27758_6_gram56_checked box27758_6_gram73_checked

private def box27758_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram54_right.bind (run row27758Orientation.signs 1 0x4396))).map Grid.toRows)
private def box27758_6_gram78_run0 : Option (Grid 12) := box27758_6_gram78_run0Rows.map Grid.ofRows
private theorem box27758_6_gram78_run0_eq : (box27758_6_gram54_right.bind (run row27758Orientation.signs 1 0x4396)) = box27758_6_gram78_run0 := by decide +kernel

private theorem box27758_6_gram78_run : box27758_6_gram54_right.bind (run row27758Orientation.signs 1 0x4396) = box27758_6_gram78_run0 :=
  box27758_6_gram78_run0_eq

private def box27758_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram78_run0 0 0 1 9 (167234068039000) false).map Grid.toRows)
private def box27758_6_gram78_left : Option (Grid 12) := box27758_6_gram78_leftRows.map Grid.ofRows
private theorem box27758_6_gram78_left_eq : splitChild? row27758Orientation.signs box27758_6_gram78_run0 0 0 1 9 (167234068039000) false = box27758_6_gram78_left := by decide +kernel

private def box27758_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram78_run0 0 0 1 9 (167234068039000) true).map Grid.toRows)
private def box27758_6_gram78_right : Option (Grid 12) := box27758_6_gram78_rightRows.map Grid.ofRows
private theorem box27758_6_gram78_right_eq : splitChild? row27758Orientation.signs box27758_6_gram78_run0 0 0 1 9 (167234068039000) true = box27758_6_gram78_right := by decide +kernel

private def box27758_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram78_left.bind (run row27758Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27758_6_gram79_run0 : Option (Grid 12) := box27758_6_gram79_run0Rows.map Grid.ofRows
private theorem box27758_6_gram79_run0_eq : (box27758_6_gram78_left.bind (run row27758Orientation.signs 1 0x4391)) = box27758_6_gram79_run0 := by decide +kernel

private theorem box27758_6_gram79_run : box27758_6_gram78_left.bind (run row27758Orientation.signs 1 0x4391) = box27758_6_gram79_run0 :=
  box27758_6_gram79_run0_eq

private def box27758_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram79_run0 0 0 4 6 (-47252465683395) false).map Grid.toRows)
private def box27758_6_gram79_left : Option (Grid 12) := box27758_6_gram79_leftRows.map Grid.ofRows
private theorem box27758_6_gram79_left_eq : splitChild? row27758Orientation.signs box27758_6_gram79_run0 0 0 4 6 (-47252465683395) false = box27758_6_gram79_left := by decide +kernel

private def box27758_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram79_run0 0 0 4 6 (-47252465683395) true).map Grid.toRows)
private def box27758_6_gram79_right : Option (Grid 12) := box27758_6_gram79_rightRows.map Grid.ofRows
private theorem box27758_6_gram79_right_eq : splitChild? row27758Orientation.signs box27758_6_gram79_run0 0 0 4 6 (-47252465683395) true = box27758_6_gram79_right := by decide +kernel

private def box27758_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram79_left.bind (run row27758Orientation.signs 3 0x534140316194))).map Grid.toRows)
private def box27758_6_gram80_run0 : Option (Grid 12) := box27758_6_gram80_run0Rows.map Grid.ofRows
private theorem box27758_6_gram80_run0_eq : (box27758_6_gram79_left.bind (run row27758Orientation.signs 3 0x534140316194)) = box27758_6_gram80_run0 := by decide +kernel

private theorem box27758_6_gram80_run : box27758_6_gram79_left.bind (run row27758Orientation.signs 3 0x534140316194) = box27758_6_gram80_run0 :=
  box27758_6_gram80_run0_eq

private def box27758_6_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram80_run0 0 0 1 9 (147664134814978) false).map Grid.toRows)
private def box27758_6_gram80_left : Option (Grid 12) := box27758_6_gram80_leftRows.map Grid.ofRows
private theorem box27758_6_gram80_left_eq : splitChild? row27758Orientation.signs box27758_6_gram80_run0 0 0 1 9 (147664134814978) false = box27758_6_gram80_left := by decide +kernel

private def box27758_6_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram80_run0 0 0 1 9 (147664134814978) true).map Grid.toRows)
private def box27758_6_gram80_right : Option (Grid 12) := box27758_6_gram80_rightRows.map Grid.ofRows
private theorem box27758_6_gram80_right_eq : splitChild? row27758Orientation.signs box27758_6_gram80_run0 0 0 1 9 (147664134814978) true = box27758_6_gram80_right := by decide +kernel

private def box27758_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram80_left.bind (run row27758Orientation.signs 21 0xa062a871a061a895a1656094618485936593849365438043874153414031439663948193439195419031))).map Grid.toRows)
private def box27758_6_gram81_run0 : Option (Grid 12) := box27758_6_gram81_run0Rows.map Grid.ofRows
private theorem box27758_6_gram81_run0_eq : (box27758_6_gram80_left.bind (run row27758Orientation.signs 21 0xa062a871a061a895a1656094618485936593849365438043874153414031439663948193439195419031)) = box27758_6_gram81_run0 := by decide +kernel

private theorem box27758_6_gram81_run : box27758_6_gram80_left.bind (run row27758Orientation.signs 21 0xa062a871a061a895a1656094618485936593849365438043874153414031439663948193439195419031) = box27758_6_gram81_run0 :=
  box27758_6_gram81_run0_eq

private def box27758_6_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram81_run0 0 0 4 6 (-58618284883656) false).map Grid.toRows)
private def box27758_6_gram81_left : Option (Grid 12) := box27758_6_gram81_leftRows.map Grid.ofRows
private theorem box27758_6_gram81_left_eq : splitChild? row27758Orientation.signs box27758_6_gram81_run0 0 0 4 6 (-58618284883656) false = box27758_6_gram81_left := by decide +kernel

private def box27758_6_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram81_run0 0 0 4 6 (-58618284883656) true).map Grid.toRows)
private def box27758_6_gram81_right : Option (Grid 12) := box27758_6_gram81_rightRows.map Grid.ofRows
private theorem box27758_6_gram81_right_eq : splitChild? row27758Orientation.signs box27758_6_gram81_run0 0 0 4 6 (-58618284883656) true = box27758_6_gram81_right := by decide +kernel

private def box27758_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram81_left.bind (run row27758Orientation.signs 13 0x85a66593a861864165415341a8404396a165619461846543a461))).map Grid.toRows)
private def box27758_6_gram82_run0 : Option (Grid 12) := box27758_6_gram82_run0Rows.map Grid.ofRows
private theorem box27758_6_gram82_run0_eq : (box27758_6_gram81_left.bind (run row27758Orientation.signs 13 0x85a66593a861864165415341a8404396a165619461846543a461)) = box27758_6_gram82_run0 := by decide +kernel

private theorem box27758_6_gram82_run : box27758_6_gram81_left.bind (run row27758Orientation.signs 13 0x85a66593a861864165415341a8404396a165619461846543a461) = box27758_6_gram82_run0 :=
  box27758_6_gram82_run0_eq

def box27758_6_gram82 : Tree 12 := .close 13 0x85a66593a861864165415341a8404396a165619461846543a461
private theorem box27758_6_gram82_checked : box27758_6_gram82.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram81_left = true :=
  Tree.checkToFrom_close_eq box27758_6_gram82_run (by decide +kernel)

private def box27758_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram81_right.bind (run row27758Orientation.signs 3 0x85a686946541))).map Grid.toRows)
private def box27758_6_gram83_run0 : Option (Grid 12) := box27758_6_gram83_run0Rows.map Grid.ofRows
private theorem box27758_6_gram83_run0_eq : (box27758_6_gram81_right.bind (run row27758Orientation.signs 3 0x85a686946541)) = box27758_6_gram83_run0 := by decide +kernel

private theorem box27758_6_gram83_run : box27758_6_gram81_right.bind (run row27758Orientation.signs 3 0x85a686946541) = box27758_6_gram83_run0 :=
  box27758_6_gram83_run0_eq

def box27758_6_gram83 : Tree 12 := .close 3 0x85a686946541
private theorem box27758_6_gram83_checked : box27758_6_gram83.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram81_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram83_run (by decide +kernel)

def box27758_6_gram81 : Tree 12 := .split 21 0xa062a871a061a895a1656094618485936593849365438043874153414031439663948193439195419031 4 6 (-58618284883656) box27758_6_gram82 box27758_6_gram83
private theorem box27758_6_gram81_checked : box27758_6_gram81.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram80_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram81_run box27758_6_gram81_left_eq box27758_6_gram81_right_eq box27758_6_gram82_checked box27758_6_gram83_checked

private def box27758_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram80_right.bind (run row27758Orientation.signs 22 0x806282a1a281a2618261864121608296a1658694619460946184608465938493819365438043439195419031))).map Grid.toRows)
private def box27758_6_gram84_run0 : Option (Grid 12) := box27758_6_gram84_run0Rows.map Grid.ofRows
private theorem box27758_6_gram84_run0_eq : (box27758_6_gram80_right.bind (run row27758Orientation.signs 22 0x806282a1a281a2618261864121608296a1658694619460946184608465938493819365438043439195419031)) = box27758_6_gram84_run0 := by decide +kernel

private theorem box27758_6_gram84_run : box27758_6_gram80_right.bind (run row27758Orientation.signs 22 0x806282a1a281a2618261864121608296a1658694619460946184608465938493819365438043439195419031) = box27758_6_gram84_run0 :=
  box27758_6_gram84_run0_eq

def box27758_6_gram84 : Tree 12 := .close 22 0x806282a1a281a2618261864121608296a1658694619460946184608465938493819365438043439195419031
private theorem box27758_6_gram84_checked : box27758_6_gram84.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram80_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram84_run (by decide +kernel)

def box27758_6_gram80 : Tree 12 := .split 3 0x534140316194 1 9 (147664134814978) box27758_6_gram81 box27758_6_gram84
private theorem box27758_6_gram80_checked : box27758_6_gram80.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram79_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram80_run box27758_6_gram80_left_eq box27758_6_gram80_right_eq box27758_6_gram81_checked box27758_6_gram84_checked

private def box27758_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram79_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_6_gram85_run0 : Option (Grid 12) := box27758_6_gram85_run0Rows.map Grid.ofRows
private theorem box27758_6_gram85_run0_eq : (box27758_6_gram79_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_6_gram85_run0 := by decide +kernel

private theorem box27758_6_gram85_run : box27758_6_gram79_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_6_gram85_run0 :=
  box27758_6_gram85_run0_eq

def box27758_6_gram85 : Tree 12 := .close 2 0x94314396
private theorem box27758_6_gram85_checked : box27758_6_gram85.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram79_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram85_run (by decide +kernel)

def box27758_6_gram79 : Tree 12 := .split 1 0x4391 4 6 (-47252465683395) box27758_6_gram80 box27758_6_gram85
private theorem box27758_6_gram79_checked : box27758_6_gram79.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram78_left = true :=
  Tree.checkToFrom_split_eq box27758_6_gram79_run box27758_6_gram79_left_eq box27758_6_gram79_right_eq box27758_6_gram80_checked box27758_6_gram85_checked

private def box27758_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_gram78_right.bind (run row27758Orientation.signs 3 0x419391434391))).map Grid.toRows)
private def box27758_6_gram86_run0 : Option (Grid 12) := box27758_6_gram86_run0Rows.map Grid.ofRows
private theorem box27758_6_gram86_run0_eq : (box27758_6_gram78_right.bind (run row27758Orientation.signs 3 0x419391434391)) = box27758_6_gram86_run0 := by decide +kernel

private theorem box27758_6_gram86_run : box27758_6_gram78_right.bind (run row27758Orientation.signs 3 0x419391434391) = box27758_6_gram86_run0 :=
  box27758_6_gram86_run0_eq

def box27758_6_gram86 : Tree 12 := .close 3 0x419391434391
private theorem box27758_6_gram86_checked : box27758_6_gram86.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram78_right = true :=
  Tree.checkToFrom_close_eq box27758_6_gram86_run (by decide +kernel)

def box27758_6_gram78 : Tree 12 := .split 1 0x4396 1 9 (167234068039000) box27758_6_gram79 box27758_6_gram86
private theorem box27758_6_gram78_checked : box27758_6_gram78.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram54_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram78_run box27758_6_gram78_left_eq box27758_6_gram78_right_eq box27758_6_gram79_checked box27758_6_gram86_checked

def box27758_6_gram54 : Tree 12 := .split 0 0x0 4 6 (-69984104083916) box27758_6_gram55 box27758_6_gram78
theorem box27758_6_gram54_checked : box27758_6_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box27758_6_gram54_run box27758_6_gram54_left_eq box27758_6_gram54_right_eq box27758_6_gram55_checked box27758_6_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
