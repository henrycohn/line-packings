module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.Bounds

/-! # Gram checks for row 17156 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram1_right.bind (run row17156Orientation.signs 1 0x5142))).map Grid.toRows)
private def box17156_13_gram47_run0 : Option (Grid 12) := box17156_13_gram47_run0Rows.map Grid.ofRows
private theorem box17156_13_gram47_run0_eq : (box17156_13_gram1_right.bind (run row17156Orientation.signs 1 0x5142)) = box17156_13_gram47_run0 := by decide +kernel

private theorem box17156_13_gram47_run : box17156_13_gram1_right.bind (run row17156Orientation.signs 1 0x5142) = box17156_13_gram47_run0 :=
  box17156_13_gram47_run0_eq

private def box17156_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram47_run0 0 0 1 6 (-150835540766312) false).map Grid.toRows)
private def box17156_13_gram47_left : Option (Grid 12) := box17156_13_gram47_leftRows.map Grid.ofRows
private theorem box17156_13_gram47_left_eq : splitChild? row17156Orientation.signs box17156_13_gram47_run0 0 0 1 6 (-150835540766312) false = box17156_13_gram47_left := by decide +kernel

private def box17156_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram47_run0 0 0 1 6 (-150835540766312) true).map Grid.toRows)
private def box17156_13_gram47_right : Option (Grid 12) := box17156_13_gram47_rightRows.map Grid.ofRows
private theorem box17156_13_gram47_right_eq : splitChild? row17156Orientation.signs box17156_13_gram47_run0 0 0 1 6 (-150835540766312) true = box17156_13_gram47_right := by decide +kernel

private def box17156_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram47_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_13_gram48_run0 : Option (Grid 12) := box17156_13_gram48_run0Rows.map Grid.ofRows
private theorem box17156_13_gram48_run0_eq : (box17156_13_gram47_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_13_gram48_run0 := by decide +kernel

private theorem box17156_13_gram48_run : box17156_13_gram47_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_13_gram48_run0 :=
  box17156_13_gram48_run0_eq

def box17156_13_gram48 : Tree 12 := .close 1 0x6021
private theorem box17156_13_gram48_checked : box17156_13_gram48.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram48_run (by decide +kernel)

private theorem box17156_13_gram49_run : box17156_13_gram47_right.bind (run row17156Orientation.signs 0 0x0) = box17156_13_gram47_right :=
  run_from_zero row17156Orientation.signs 0 box17156_13_gram47_right

private def box17156_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram47_right 0 0 1 2 (93441582791487) false).map Grid.toRows)
private def box17156_13_gram49_left : Option (Grid 12) := box17156_13_gram49_leftRows.map Grid.ofRows
private theorem box17156_13_gram49_left_eq : splitChild? row17156Orientation.signs box17156_13_gram47_right 0 0 1 2 (93441582791487) false = box17156_13_gram49_left := by decide +kernel

private def box17156_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram47_right 0 0 1 2 (93441582791487) true).map Grid.toRows)
private def box17156_13_gram49_right : Option (Grid 12) := box17156_13_gram49_rightRows.map Grid.ofRows
private theorem box17156_13_gram49_right_eq : splitChild? row17156Orientation.signs box17156_13_gram47_right 0 0 1 2 (93441582791487) true = box17156_13_gram49_right := by decide +kernel

private def box17156_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram49_left.bind (run row17156Orientation.signs 10 0x87a171647432b243736271625132632143213210))).map Grid.toRows)
private def box17156_13_gram50_run0 : Option (Grid 12) := box17156_13_gram50_run0Rows.map Grid.ofRows
private theorem box17156_13_gram50_run0_eq : (box17156_13_gram49_left.bind (run row17156Orientation.signs 10 0x87a171647432b243736271625132632143213210)) = box17156_13_gram50_run0 := by decide +kernel

private theorem box17156_13_gram50_run : box17156_13_gram49_left.bind (run row17156Orientation.signs 10 0x87a171647432b243736271625132632143213210) = box17156_13_gram50_run0 :=
  box17156_13_gram50_run0_eq

private def box17156_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram50_run0 0 0 1 6 (-135578707377567) false).map Grid.toRows)
private def box17156_13_gram50_left : Option (Grid 12) := box17156_13_gram50_leftRows.map Grid.ofRows
private theorem box17156_13_gram50_left_eq : splitChild? row17156Orientation.signs box17156_13_gram50_run0 0 0 1 6 (-135578707377567) false = box17156_13_gram50_left := by decide +kernel

private def box17156_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram50_run0 0 0 1 6 (-135578707377567) true).map Grid.toRows)
private def box17156_13_gram50_right : Option (Grid 12) := box17156_13_gram50_rightRows.map Grid.ofRows
private theorem box17156_13_gram50_right_eq : splitChild? row17156Orientation.signs box17156_13_gram50_run0 0 0 1 6 (-135578707377567) true = box17156_13_gram50_right := by decide +kernel

private def box17156_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram50_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_13_gram51_run0 : Option (Grid 12) := box17156_13_gram51_run0Rows.map Grid.ofRows
private theorem box17156_13_gram51_run0_eq : (box17156_13_gram50_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_13_gram51_run0 := by decide +kernel

private theorem box17156_13_gram51_run : box17156_13_gram50_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_13_gram51_run0 :=
  box17156_13_gram51_run0_eq

def box17156_13_gram51 : Tree 12 := .close 1 0x6021
private theorem box17156_13_gram51_checked : box17156_13_gram51.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram51_run (by decide +kernel)

private def box17156_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram50_right.bind (run row17156Orientation.signs 25 0x82b5b2a4ba8484a282b5b2a482a1a27171648432743282a1ba6182a7b1a6a16473a2a672a642a3428571a271a2767164a641))).map Grid.toRows)
private def box17156_13_gram52_run0 : Option (Grid 12) := box17156_13_gram52_run0Rows.map Grid.ofRows
private theorem box17156_13_gram52_run0_eq : (box17156_13_gram50_right.bind (run row17156Orientation.signs 25 0x82b5b2a4ba8484a282b5b2a482a1a27171648432743282a1ba6182a7b1a6a16473a2a672a642a3428571a271a2767164a641)) = box17156_13_gram52_run0 := by decide +kernel

private theorem box17156_13_gram52_run : box17156_13_gram50_right.bind (run row17156Orientation.signs 25 0x82b5b2a4ba8484a282b5b2a482a1a27171648432743282a1ba6182a7b1a6a16473a2a672a642a3428571a271a2767164a641) = box17156_13_gram52_run0 :=
  box17156_13_gram52_run0_eq

private def box17156_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram52_run0 0 0 1 2 (85277190049642) false).map Grid.toRows)
private def box17156_13_gram52_left : Option (Grid 12) := box17156_13_gram52_leftRows.map Grid.ofRows
private theorem box17156_13_gram52_left_eq : splitChild? row17156Orientation.signs box17156_13_gram52_run0 0 0 1 2 (85277190049642) false = box17156_13_gram52_left := by decide +kernel

private def box17156_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram52_run0 0 0 1 2 (85277190049642) true).map Grid.toRows)
private def box17156_13_gram52_right : Option (Grid 12) := box17156_13_gram52_rightRows.map Grid.ofRows
private theorem box17156_13_gram52_right_eq : splitChild? row17156Orientation.signs box17156_13_gram52_run0 0 0 1 2 (85277190049642) true = box17156_13_gram52_right := by decide +kernel

private def box17156_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram52_left.bind (run row17156Orientation.signs 32 0x71a57185a175a1b4ba84b15451a254328132513287a182a1a271a521a5b85197b1a682b5a164916384a253a2a382a6726372813282a1a271a5218521a3217321a5b8519782b5b2a4ba84a16471649163b24384a2a672637271628132513282a1a271852174217321632143213210))).map Grid.toRows)
private def box17156_13_gram53_run0 : Option (Grid 12) := box17156_13_gram53_run0Rows.map Grid.ofRows
private theorem box17156_13_gram53_run0_eq : (box17156_13_gram52_left.bind (run row17156Orientation.signs 32 0x71a57185a175a1b4ba84b15451a254328132513287a182a1a271a521a5b85197b1a682b5a164916384a253a2a382a6726372813282a1a271a5218521a3217321a5b8519782b5b2a4ba84a16471649163b24384a2a672637271628132513282a1a271852174217321632143213210)) = box17156_13_gram53_run0 := by decide +kernel

private def box17156_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram53_run0.bind (run row17156Orientation.signs 23 0x71a57185a175a1b4ba84b15451a254328132513287a182a1a271a521a5b85197b1a682b5a164916384a253a2a382))).map Grid.toRows)
private def box17156_13_gram53_run32 : Option (Grid 12) := box17156_13_gram53_run32Rows.map Grid.ofRows
private theorem box17156_13_gram53_run32_eq : (box17156_13_gram53_run0.bind (run row17156Orientation.signs 23 0x71a57185a175a1b4ba84b15451a254328132513287a182a1a271a521a5b85197b1a682b5a164916384a253a2a382)) = box17156_13_gram53_run32 := by decide +kernel

private theorem box17156_13_gram53_run : box17156_13_gram52_left.bind (run row17156Orientation.signs 55 0x71a57185a175a1b4ba84b15451a254328132513287a182a1a271a521a5b85197b1a682b5a164916384a253a2a382a6726372813282a1a271a5218521a3217321a5b8519782b5b2a4ba84a16471649163b24384a2a672637271628132513282a1a271852174217321632143213210) = box17156_13_gram53_run32 :=
  run_from_eq row17156Orientation.signs 32 23 0x71a57185a175a1b4ba84b15451a254328132513287a182a1a271a521a5b85197b1a682b5a164916384a253a2a382a6726372813282a1a271a5218521a3217321a5b8519782b5b2a4ba84a16471649163b24384a2a672637271628132513282a1a271852174217321632143213210 box17156_13_gram53_run0_eq (box17156_13_gram53_run32_eq)

def box17156_13_gram53 : Tree 12 := .close 55 0x71a57185a175a1b4ba84b15451a254328132513287a182a1a271a521a5b85197b1a682b5a164916384a253a2a382a6726372813282a1a271a5218521a3217321a5b8519782b5b2a4ba84a16471649163b24384a2a672637271628132513282a1a271852174217321632143213210
private theorem box17156_13_gram53_checked : box17156_13_gram53.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram53_run (by decide +kernel)

private def box17156_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram52_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_13_gram54_run0 : Option (Grid 12) := box17156_13_gram54_run0Rows.map Grid.ofRows
private theorem box17156_13_gram54_run0_eq : (box17156_13_gram52_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_13_gram54_run0 := by decide +kernel

private theorem box17156_13_gram54_run : box17156_13_gram52_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_13_gram54_run0 :=
  box17156_13_gram54_run0_eq

def box17156_13_gram54 : Tree 12 := .close 1 0x6021
private theorem box17156_13_gram54_checked : box17156_13_gram54.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram54_run (by decide +kernel)

def box17156_13_gram52 : Tree 12 := .split 25 0x82b5b2a4ba8484a282b5b2a482a1a27171648432743282a1ba6182a7b1a6a16473a2a672a642a3428571a271a2767164a641 1 2 (85277190049642) box17156_13_gram53 box17156_13_gram54
private theorem box17156_13_gram52_checked : box17156_13_gram52.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram52_run box17156_13_gram52_left_eq box17156_13_gram52_right_eq box17156_13_gram53_checked box17156_13_gram54_checked

def box17156_13_gram50 : Tree 12 := .split 10 0x87a171647432b243736271625132632143213210 1 6 (-135578707377567) box17156_13_gram51 box17156_13_gram52
private theorem box17156_13_gram50_checked : box17156_13_gram50.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram50_run box17156_13_gram50_left_eq box17156_13_gram50_right_eq box17156_13_gram51_checked box17156_13_gram52_checked

private def box17156_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram49_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_13_gram55_run0 : Option (Grid 12) := box17156_13_gram55_run0Rows.map Grid.ofRows
private theorem box17156_13_gram55_run0_eq : (box17156_13_gram49_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_13_gram55_run0 := by decide +kernel

private theorem box17156_13_gram55_run : box17156_13_gram49_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_13_gram55_run0 :=
  box17156_13_gram55_run0_eq

def box17156_13_gram55 : Tree 12 := .close 1 0x6021
private theorem box17156_13_gram55_checked : box17156_13_gram55.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram55_run (by decide +kernel)

def box17156_13_gram49 : Tree 12 := .split 0 0x0 1 2 (93441582791487) box17156_13_gram50 box17156_13_gram55
private theorem box17156_13_gram49_checked : box17156_13_gram49.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram49_run box17156_13_gram49_left_eq box17156_13_gram49_right_eq box17156_13_gram50_checked box17156_13_gram55_checked

def box17156_13_gram47 : Tree 12 := .split 1 0x5142 1 6 (-150835540766312) box17156_13_gram48 box17156_13_gram49
theorem box17156_13_gram47_checked : box17156_13_gram47.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram47_run box17156_13_gram47_left_eq box17156_13_gram47_right_eq box17156_13_gram48_checked box17156_13_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
