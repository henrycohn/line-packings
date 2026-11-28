module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram45_run : box27686_12_gram23_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram23_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram23_right

private def box27686_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram23_right 0 0 1 7 (-159657939421677) false).map Grid.toRows)
private def box27686_12_gram45_left : Option (Grid 12) := box27686_12_gram45_leftRows.map Grid.ofRows
private theorem box27686_12_gram45_left_eq : splitChild? row27686Orientation.signs box27686_12_gram23_right 0 0 1 7 (-159657939421677) false = box27686_12_gram45_left := by decide +kernel

private def box27686_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram23_right 0 0 1 7 (-159657939421677) true).map Grid.toRows)
private def box27686_12_gram45_right : Option (Grid 12) := box27686_12_gram45_rightRows.map Grid.ofRows
private theorem box27686_12_gram45_right_eq : splitChild? row27686Orientation.signs box27686_12_gram23_right 0 0 1 7 (-159657939421677) true = box27686_12_gram45_right := by decide +kernel

private def box27686_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram45_left.bind (run row27686Orientation.signs 14 0x50212130321092302130321090739541974021305471327170417531))).map Grid.toRows)
private def box27686_12_gram46_run0 : Option (Grid 12) := box27686_12_gram46_run0Rows.map Grid.ofRows
private theorem box27686_12_gram46_run0_eq : (box27686_12_gram45_left.bind (run row27686Orientation.signs 14 0x50212130321092302130321090739541974021305471327170417531)) = box27686_12_gram46_run0 := by decide +kernel

private theorem box27686_12_gram46_run : box27686_12_gram45_left.bind (run row27686Orientation.signs 14 0x50212130321092302130321090739541974021305471327170417531) = box27686_12_gram46_run0 :=
  box27686_12_gram46_run0_eq

private def box27686_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram46_run0 0 0 1 10 (66866579998566) false).map Grid.toRows)
private def box27686_12_gram46_left : Option (Grid 12) := box27686_12_gram46_leftRows.map Grid.ofRows
private theorem box27686_12_gram46_left_eq : splitChild? row27686Orientation.signs box27686_12_gram46_run0 0 0 1 10 (66866579998566) false = box27686_12_gram46_left := by decide +kernel

private def box27686_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram46_run0 0 0 1 10 (66866579998566) true).map Grid.toRows)
private def box27686_12_gram46_right : Option (Grid 12) := box27686_12_gram46_rightRows.map Grid.ofRows
private theorem box27686_12_gram46_right_eq : splitChild? row27686Orientation.signs box27686_12_gram46_run0 0 0 1 10 (66866579998566) true = box27686_12_gram46_right := by decide +kernel

private def box27686_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram46_left.bind (run row27686Orientation.signs 14 0x703171a4a1749073a471974071a4a174a471632071a4a974a174a451))).map Grid.toRows)
private def box27686_12_gram47_run0 : Option (Grid 12) := box27686_12_gram47_run0Rows.map Grid.ofRows
private theorem box27686_12_gram47_run0_eq : (box27686_12_gram46_left.bind (run row27686Orientation.signs 14 0x703171a4a1749073a471974071a4a174a471632071a4a974a174a451)) = box27686_12_gram47_run0 := by decide +kernel

private theorem box27686_12_gram47_run : box27686_12_gram46_left.bind (run row27686Orientation.signs 14 0x703171a4a1749073a471974071a4a174a471632071a4a974a174a451) = box27686_12_gram47_run0 :=
  box27686_12_gram47_run0_eq

private def box27686_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram47_run0 0 0 3 7 (-9700476232996) false).map Grid.toRows)
private def box27686_12_gram47_left : Option (Grid 12) := box27686_12_gram47_leftRows.map Grid.ofRows
private theorem box27686_12_gram47_left_eq : splitChild? row27686Orientation.signs box27686_12_gram47_run0 0 0 3 7 (-9700476232996) false = box27686_12_gram47_left := by decide +kernel

private def box27686_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram47_run0 0 0 3 7 (-9700476232996) true).map Grid.toRows)
private def box27686_12_gram47_right : Option (Grid 12) := box27686_12_gram47_rightRows.map Grid.ofRows
private theorem box27686_12_gram47_right_eq : splitChild? row27686Orientation.signs box27686_12_gram47_run0 0 0 3 7 (-9700476232996) true = box27686_12_gram47_right := by decide +kernel

private def box27686_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram47_left.bind (run row27686Orientation.signs 32 0x82a752a721a763978793967395737563985376536072a271a25140318521532163704370321082a752a721a763978793967395737563985376536072a271a2518521532163709740321082a752a721a76397a271a25140314370974021a796739573907375637653a2514031437021a76397a471a25121a79673a071a251703140315321637043709740713021a76072a25152a721a7a174765375a1a471a271a251703121a7a174a471a25153217130321052a721a7a271a2517031713021a7a174a471a2517031713075a17031))).map Grid.toRows)
private def box27686_12_gram48_run0 : Option (Grid 12) := box27686_12_gram48_run0Rows.map Grid.ofRows
private theorem box27686_12_gram48_run0_eq : (box27686_12_gram47_left.bind (run row27686Orientation.signs 32 0x82a752a721a763978793967395737563985376536072a271a25140318521532163704370321082a752a721a763978793967395737563985376536072a271a2518521532163709740321082a752a721a76397a271a25140314370974021a796739573907375637653a2514031437021a76397a471a25121a79673a071a251703140315321637043709740713021a76072a25152a721a7a174765375a1a471a271a251703121a7a174a471a25153217130321052a721a7a271a2517031713021a7a174a471a2517031713075a17031)) = box27686_12_gram48_run0 := by decide +kernel

private def box27686_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram48_run0.bind (run row27686Orientation.signs 32 0x82a752a721a763978793967395737563985376536072a271a25140318521532163704370321082a752a721a763978793967395737563985376536072a271a2518521532163709740321082a752a721a76397a271a25140314370974021a796739573907375637653a2514031437021a76397a471a25121a79673a071a251703140315321637043709740713021a7))).map Grid.toRows)
private def box27686_12_gram48_run32 : Option (Grid 12) := box27686_12_gram48_run32Rows.map Grid.ofRows
private theorem box27686_12_gram48_run32_eq : (box27686_12_gram48_run0.bind (run row27686Orientation.signs 32 0x82a752a721a763978793967395737563985376536072a271a25140318521532163704370321082a752a721a763978793967395737563985376536072a271a2518521532163709740321082a752a721a76397a271a25140314370974021a796739573907375637653a2514031437021a76397a471a25121a79673a071a251703140315321637043709740713021a7)) = box27686_12_gram48_run32 := by decide +kernel

private def box27686_12_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram48_run32.bind (run row27686Orientation.signs 32 0x82a752a721a763978793967395737563985376536072a271a25140318521532163704370321082a752a721a763978793967395737563985376536072a271a2518521532163709740321082a752a7))).map Grid.toRows)
private def box27686_12_gram48_run64 : Option (Grid 12) := box27686_12_gram48_run64Rows.map Grid.ofRows
private theorem box27686_12_gram48_run64_eq : (box27686_12_gram48_run32.bind (run row27686Orientation.signs 32 0x82a752a721a763978793967395737563985376536072a271a25140318521532163704370321082a752a721a763978793967395737563985376536072a271a2518521532163709740321082a752a7)) = box27686_12_gram48_run64 := by decide +kernel

private def box27686_12_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram48_run64.bind (run row27686Orientation.signs 7 0x82a752a721a76397879396739573))).map Grid.toRows)
private def box27686_12_gram48_run96 : Option (Grid 12) := box27686_12_gram48_run96Rows.map Grid.ofRows
private theorem box27686_12_gram48_run96_eq : (box27686_12_gram48_run64.bind (run row27686Orientation.signs 7 0x82a752a721a76397879396739573)) = box27686_12_gram48_run96 := by decide +kernel

private theorem box27686_12_gram48_run : box27686_12_gram47_left.bind (run row27686Orientation.signs 103 0x82a752a721a763978793967395737563985376536072a271a25140318521532163704370321082a752a721a763978793967395737563985376536072a271a2518521532163709740321082a752a721a76397a271a25140314370974021a796739573907375637653a2514031437021a76397a471a25121a79673a071a251703140315321637043709740713021a76072a25152a721a7a174765375a1a471a271a251703121a7a174a471a25153217130321052a721a7a271a2517031713021a7a174a471a2517031713075a17031) = box27686_12_gram48_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0x82a752a721a763978793967395737563985376536072a271a25140318521532163704370321082a752a721a763978793967395737563985376536072a271a2518521532163709740321082a752a721a76397a271a25140314370974021a796739573907375637653a2514031437021a76397a471a25121a79673a071a251703140315321637043709740713021a76072a25152a721a7a174765375a1a471a271a251703121a7a174a471a25153217130321052a721a7a271a2517031713021a7a174a471a2517031713075a17031 box27686_12_gram48_run0_eq (run_from_eq row27686Orientation.signs 32 39 0x82a752a721a763978793967395737563985376536072a271a25140318521532163704370321082a752a721a763978793967395737563985376536072a271a2518521532163709740321082a752a721a76397a271a25140314370974021a796739573907375637653a2514031437021a76397a471a25121a79673a071a251703140315321637043709740713021a7 box27686_12_gram48_run32_eq (run_from_eq row27686Orientation.signs 32 7 0x82a752a721a763978793967395737563985376536072a271a25140318521532163704370321082a752a721a763978793967395737563985376536072a271a2518521532163709740321082a752a7 box27686_12_gram48_run64_eq (box27686_12_gram48_run96_eq)))

private def box27686_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram48_run96 0 0 1 10 (44999188143483) false).map Grid.toRows)
private def box27686_12_gram48_left : Option (Grid 12) := box27686_12_gram48_leftRows.map Grid.ofRows
private theorem box27686_12_gram48_left_eq : splitChild? row27686Orientation.signs box27686_12_gram48_run96 0 0 1 10 (44999188143483) false = box27686_12_gram48_left := by decide +kernel

private def box27686_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram48_run96 0 0 1 10 (44999188143483) true).map Grid.toRows)
private def box27686_12_gram48_right : Option (Grid 12) := box27686_12_gram48_rightRows.map Grid.ofRows
private theorem box27686_12_gram48_right_eq : splitChild? row27686Orientation.signs box27686_12_gram48_run96 0 0 1 10 (44999188143483) true = box27686_12_gram48_right := by decide +kernel

private def box27686_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram48_left.bind (run row27686Orientation.signs 2 0x82a1a251))).map Grid.toRows)
private def box27686_12_gram49_run0 : Option (Grid 12) := box27686_12_gram49_run0Rows.map Grid.ofRows
private theorem box27686_12_gram49_run0_eq : (box27686_12_gram48_left.bind (run row27686Orientation.signs 2 0x82a1a251)) = box27686_12_gram49_run0 := by decide +kernel

private theorem box27686_12_gram49_run : box27686_12_gram48_left.bind (run row27686Orientation.signs 2 0x82a1a251) = box27686_12_gram49_run0 :=
  box27686_12_gram49_run0_eq

def box27686_12_gram49 : Tree 12 := .close 2 0x82a1a251
private theorem box27686_12_gram49_checked : box27686_12_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram49_run (by decide +kernel)

private def box27686_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram48_right.bind (run row27686Orientation.signs 32 0x70a880a7a09787a380a38793a98390739853a072a071a251a341703185215321a9707130321073a882a752a721a771a48793957375639853a07275a1a471a271a251a34185215321637097403210))).map Grid.toRows)
private def box27686_12_gram50_run0 : Option (Grid 12) := box27686_12_gram50_run0Rows.map Grid.ofRows
private theorem box27686_12_gram50_run0_eq : (box27686_12_gram48_right.bind (run row27686Orientation.signs 32 0x70a880a7a09787a380a38793a98390739853a072a071a251a341703185215321a9707130321073a882a752a721a771a48793957375639853a07275a1a471a271a251a34185215321637097403210)) = box27686_12_gram50_run0 := by decide +kernel

private def box27686_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram50_run0.bind (run row27686Orientation.signs 7 0x70a880a7a09787a380a38793a983))).map Grid.toRows)
private def box27686_12_gram50_run32 : Option (Grid 12) := box27686_12_gram50_run32Rows.map Grid.ofRows
private theorem box27686_12_gram50_run32_eq : (box27686_12_gram50_run0.bind (run row27686Orientation.signs 7 0x70a880a7a09787a380a38793a983)) = box27686_12_gram50_run32 := by decide +kernel

private theorem box27686_12_gram50_run : box27686_12_gram48_right.bind (run row27686Orientation.signs 39 0x70a880a7a09787a380a38793a98390739853a072a071a251a341703185215321a9707130321073a882a752a721a771a48793957375639853a07275a1a471a271a251a34185215321637097403210) = box27686_12_gram50_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x70a880a7a09787a380a38793a98390739853a072a071a251a341703185215321a9707130321073a882a752a721a771a48793957375639853a07275a1a471a271a251a34185215321637097403210 box27686_12_gram50_run0_eq (box27686_12_gram50_run32_eq)

def box27686_12_gram50 : Tree 12 := .close 39 0x70a880a7a09787a380a38793a98390739853a072a071a251a341703185215321a9707130321073a882a752a721a771a48793957375639853a07275a1a471a271a251a34185215321637097403210
private theorem box27686_12_gram50_checked : box27686_12_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram50_run (by decide +kernel)

def box27686_12_gram48 : Tree 12 := .split 103 0x82a752a721a763978793967395737563985376536072a271a25140318521532163704370321082a752a721a763978793967395737563985376536072a271a2518521532163709740321082a752a721a76397a271a25140314370974021a796739573907375637653a2514031437021a76397a471a25121a79673a071a251703140315321637043709740713021a76072a25152a721a7a174765375a1a471a271a251703121a7a174a471a25153217130321052a721a7a271a2517031713021a7a174a471a2517031713075a17031 1 10 (44999188143483) box27686_12_gram49 box27686_12_gram50
private theorem box27686_12_gram48_checked : box27686_12_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram48_run box27686_12_gram48_left_eq box27686_12_gram48_right_eq box27686_12_gram49_checked box27686_12_gram50_checked

private def box27686_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram47_right.bind (run row27686Orientation.signs 25 0x918298728732813282a18291a271a251732197408230713021303210a17491749273917321739073a4713271703197407130))).map Grid.toRows)
private def box27686_12_gram51_run0 : Option (Grid 12) := box27686_12_gram51_run0Rows.map Grid.ofRows
private theorem box27686_12_gram51_run0_eq : (box27686_12_gram47_right.bind (run row27686Orientation.signs 25 0x918298728732813282a18291a271a251732197408230713021303210a17491749273917321739073a4713271703197407130)) = box27686_12_gram51_run0 := by decide +kernel

private theorem box27686_12_gram51_run : box27686_12_gram47_right.bind (run row27686Orientation.signs 25 0x918298728732813282a18291a271a251732197408230713021303210a17491749273917321739073a4713271703197407130) = box27686_12_gram51_run0 :=
  box27686_12_gram51_run0_eq

def box27686_12_gram51 : Tree 12 := .close 25 0x918298728732813282a18291a271a251732197408230713021303210a17491749273917321739073a4713271703197407130
private theorem box27686_12_gram51_checked : box27686_12_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram51_run (by decide +kernel)

def box27686_12_gram47 : Tree 12 := .split 14 0x703171a4a1749073a471974071a4a174a471632071a4a974a174a451 3 7 (-9700476232996) box27686_12_gram48 box27686_12_gram51
private theorem box27686_12_gram47_checked : box27686_12_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram47_run box27686_12_gram47_left_eq box27686_12_gram47_right_eq box27686_12_gram48_checked box27686_12_gram51_checked

private def box27686_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram46_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_12_gram52_run0 : Option (Grid 12) := box27686_12_gram52_run0Rows.map Grid.ofRows
private theorem box27686_12_gram52_run0_eq : (box27686_12_gram46_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_12_gram52_run0 := by decide +kernel

private theorem box27686_12_gram52_run : box27686_12_gram46_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_12_gram52_run0 :=
  box27686_12_gram52_run0_eq

private def box27686_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram52_run0 0 0 3 7 (-9700476232996) false).map Grid.toRows)
private def box27686_12_gram52_left : Option (Grid 12) := box27686_12_gram52_leftRows.map Grid.ofRows
private theorem box27686_12_gram52_left_eq : splitChild? row27686Orientation.signs box27686_12_gram52_run0 0 0 3 7 (-9700476232996) false = box27686_12_gram52_left := by decide +kernel

private def box27686_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram52_run0 0 0 3 7 (-9700476232996) true).map Grid.toRows)
private def box27686_12_gram52_right : Option (Grid 12) := box27686_12_gram52_rightRows.map Grid.ofRows
private theorem box27686_12_gram52_right_eq : splitChild? row27686Orientation.signs box27686_12_gram52_run0 0 0 3 7 (-9700476232996) true = box27686_12_gram52_right := by decide +kernel

private def box27686_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram52_left.bind (run row27686Orientation.signs 18 0x9073a471a04140314370974071309073a471703140314370974071307031713070317130))).map Grid.toRows)
private def box27686_12_gram53_run0 : Option (Grid 12) := box27686_12_gram53_run0Rows.map Grid.ofRows
private theorem box27686_12_gram53_run0_eq : (box27686_12_gram52_left.bind (run row27686Orientation.signs 18 0x9073a471a04140314370974071309073a471703140314370974071307031713070317130)) = box27686_12_gram53_run0 := by decide +kernel

private theorem box27686_12_gram53_run : box27686_12_gram52_left.bind (run row27686Orientation.signs 18 0x9073a471a04140314370974071309073a471703140314370974071307031713070317130) = box27686_12_gram53_run0 :=
  box27686_12_gram53_run0_eq

private def box27686_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram53_run0 0 0 1 10 (89996621154171) false).map Grid.toRows)
private def box27686_12_gram53_left : Option (Grid 12) := box27686_12_gram53_leftRows.map Grid.ofRows
private theorem box27686_12_gram53_left_eq : splitChild? row27686Orientation.signs box27686_12_gram53_run0 0 0 1 10 (89996621154171) false = box27686_12_gram53_left := by decide +kernel

private def box27686_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram53_run0 0 0 1 10 (89996621154171) true).map Grid.toRows)
private def box27686_12_gram53_right : Option (Grid 12) := box27686_12_gram53_rightRows.map Grid.ofRows
private theorem box27686_12_gram53_right_eq : splitChild? row27686Orientation.signs box27686_12_gram53_run0 0 0 1 10 (89996621154171) true = box27686_12_gram53_right := by decide +kernel

private def box27686_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram53_left.bind (run row27686Orientation.signs 11 0xa097a983a341a041a970987087a380a3a471a071a341))).map Grid.toRows)
private def box27686_12_gram54_run0 : Option (Grid 12) := box27686_12_gram54_run0Rows.map Grid.ofRows
private theorem box27686_12_gram54_run0_eq : (box27686_12_gram53_left.bind (run row27686Orientation.signs 11 0xa097a983a341a041a970987087a380a3a471a071a341)) = box27686_12_gram54_run0 := by decide +kernel

private theorem box27686_12_gram54_run : box27686_12_gram53_left.bind (run row27686Orientation.signs 11 0xa097a983a341a041a970987087a380a3a471a071a341) = box27686_12_gram54_run0 :=
  box27686_12_gram54_run0_eq

def box27686_12_gram54 : Tree 12 := .close 11 0xa097a983a341a041a970987087a380a3a471a071a341
private theorem box27686_12_gram54_checked : box27686_12_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram54_run (by decide +kernel)

private def box27686_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram53_right.bind (run row27686Orientation.signs 23 0xa097a094a983a341a490a970987080a980a3a983a051a0415041a970987087a380a354a1a471a051a341a0414370))).map Grid.toRows)
private def box27686_12_gram55_run0 : Option (Grid 12) := box27686_12_gram55_run0Rows.map Grid.ofRows
private theorem box27686_12_gram55_run0_eq : (box27686_12_gram53_right.bind (run row27686Orientation.signs 23 0xa097a094a983a341a490a970987080a980a3a983a051a0415041a970987087a380a354a1a471a051a341a0414370)) = box27686_12_gram55_run0 := by decide +kernel

private theorem box27686_12_gram55_run : box27686_12_gram53_right.bind (run row27686Orientation.signs 23 0xa097a094a983a341a490a970987080a980a3a983a051a0415041a970987087a380a354a1a471a051a341a0414370) = box27686_12_gram55_run0 :=
  box27686_12_gram55_run0_eq

def box27686_12_gram55 : Tree 12 := .close 23 0xa097a094a983a341a490a970987080a980a3a983a051a0415041a970987087a380a354a1a471a051a341a0414370
private theorem box27686_12_gram55_checked : box27686_12_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram55_run (by decide +kernel)

def box27686_12_gram53 : Tree 12 := .split 18 0x9073a471a04140314370974071309073a471703140314370974071307031713070317130 1 10 (89996621154171) box27686_12_gram54 box27686_12_gram55
private theorem box27686_12_gram53_checked : box27686_12_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram53_run box27686_12_gram53_left_eq box27686_12_gram53_right_eq box27686_12_gram54_checked box27686_12_gram55_checked

private def box27686_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram52_right.bind (run row27686Orientation.signs 17 0x73a88793a372a2719821732132109174927391739740823071302130327170317130))).map Grid.toRows)
private def box27686_12_gram56_run0 : Option (Grid 12) := box27686_12_gram56_run0Rows.map Grid.ofRows
private theorem box27686_12_gram56_run0_eq : (box27686_12_gram52_right.bind (run row27686Orientation.signs 17 0x73a88793a372a2719821732132109174927391739740823071302130327170317130)) = box27686_12_gram56_run0 := by decide +kernel

private theorem box27686_12_gram56_run : box27686_12_gram52_right.bind (run row27686Orientation.signs 17 0x73a88793a372a2719821732132109174927391739740823071302130327170317130) = box27686_12_gram56_run0 :=
  box27686_12_gram56_run0_eq

def box27686_12_gram56 : Tree 12 := .close 17 0x73a88793a372a2719821732132109174927391739740823071302130327170317130
private theorem box27686_12_gram56_checked : box27686_12_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram56_run (by decide +kernel)

def box27686_12_gram52 : Tree 12 := .split 1 0xa974 3 7 (-9700476232996) box27686_12_gram53 box27686_12_gram56
private theorem box27686_12_gram52_checked : box27686_12_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram52_run box27686_12_gram52_left_eq box27686_12_gram52_right_eq box27686_12_gram53_checked box27686_12_gram56_checked

def box27686_12_gram46 : Tree 12 := .split 14 0x50212130321092302130321090739541974021305471327170417531 1 10 (66866579998566) box27686_12_gram47 box27686_12_gram52
private theorem box27686_12_gram46_checked : box27686_12_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram46_run box27686_12_gram46_left_eq box27686_12_gram46_right_eq box27686_12_gram47_checked box27686_12_gram52_checked

private theorem box27686_12_gram57_run : box27686_12_gram45_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram45_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram45_right

private def box27686_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram45_right 0 0 1 10 (66595385197877) false).map Grid.toRows)
private def box27686_12_gram57_left : Option (Grid 12) := box27686_12_gram57_leftRows.map Grid.ofRows
private theorem box27686_12_gram57_left_eq : splitChild? row27686Orientation.signs box27686_12_gram45_right 0 0 1 10 (66595385197877) false = box27686_12_gram57_left := by decide +kernel

private def box27686_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram45_right 0 0 1 10 (66595385197877) true).map Grid.toRows)
private def box27686_12_gram57_right : Option (Grid 12) := box27686_12_gram57_rightRows.map Grid.ofRows
private theorem box27686_12_gram57_right_eq : splitChild? row27686Orientation.signs box27686_12_gram45_right 0 0 1 10 (66595385197877) true = box27686_12_gram57_right := by decide +kernel

private theorem box27686_12_gram58_run : box27686_12_gram57_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram57_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram57_left

private def box27686_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram57_left 0 0 3 7 (-9700476232996) false).map Grid.toRows)
private def box27686_12_gram58_left : Option (Grid 12) := box27686_12_gram58_leftRows.map Grid.ofRows
private theorem box27686_12_gram58_left_eq : splitChild? row27686Orientation.signs box27686_12_gram57_left 0 0 3 7 (-9700476232996) false = box27686_12_gram58_left := by decide +kernel

private def box27686_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram57_left 0 0 3 7 (-9700476232996) true).map Grid.toRows)
private def box27686_12_gram58_right : Option (Grid 12) := box27686_12_gram58_rightRows.map Grid.ofRows
private theorem box27686_12_gram58_right_eq : splitChild? row27686Orientation.signs box27686_12_gram57_left 0 0 3 7 (-9700476232996) true = box27686_12_gram58_right := by decide +kernel

private theorem box27686_12_gram59_run : box27686_12_gram58_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram58_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram58_left

private def box27686_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram58_left 0 0 1 7 (-136392300865727) false).map Grid.toRows)
private def box27686_12_gram59_left : Option (Grid 12) := box27686_12_gram59_leftRows.map Grid.ofRows
private theorem box27686_12_gram59_left_eq : splitChild? row27686Orientation.signs box27686_12_gram58_left 0 0 1 7 (-136392300865727) false = box27686_12_gram59_left := by decide +kernel

private def box27686_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram58_left 0 0 1 7 (-136392300865727) true).map Grid.toRows)
private def box27686_12_gram59_right : Option (Grid 12) := box27686_12_gram59_rightRows.map Grid.ofRows
private theorem box27686_12_gram59_right_eq : splitChild? row27686Orientation.signs box27686_12_gram58_left 0 0 1 7 (-136392300865727) true = box27686_12_gram59_right := by decide +kernel

private def box27686_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram59_left.bind (run row27686Orientation.signs 14 0x73a88793a34198319140917343919740917390739740a47197417031))).map Grid.toRows)
private def box27686_12_gram60_run0 : Option (Grid 12) := box27686_12_gram60_run0Rows.map Grid.ofRows
private theorem box27686_12_gram60_run0_eq : (box27686_12_gram59_left.bind (run row27686Orientation.signs 14 0x73a88793a34198319140917343919740917390739740a47197417031)) = box27686_12_gram60_run0 := by decide +kernel

private theorem box27686_12_gram60_run : box27686_12_gram59_left.bind (run row27686Orientation.signs 14 0x73a88793a34198319140917343919740917390739740a47197417031) = box27686_12_gram60_run0 :=
  box27686_12_gram60_run0_eq

def box27686_12_gram60 : Tree 12 := .close 14 0x73a88793a34198319140917343919740917390739740a47197417031
private theorem box27686_12_gram60_checked : box27686_12_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram60_run (by decide +kernel)

private def box27686_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram59_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_12_gram61_run0 : Option (Grid 12) := box27686_12_gram61_run0Rows.map Grid.ofRows
private theorem box27686_12_gram61_run0_eq : (box27686_12_gram59_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_12_gram61_run0 := by decide +kernel

private theorem box27686_12_gram61_run : box27686_12_gram59_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_12_gram61_run0 :=
  box27686_12_gram61_run0_eq

private def box27686_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram61_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram61_left : Option (Grid 12) := box27686_12_gram61_leftRows.map Grid.ofRows
private theorem box27686_12_gram61_left_eq : splitChild? row27686Orientation.signs box27686_12_gram61_run0 0 0 1 10 (43329746641927) false = box27686_12_gram61_left := by decide +kernel

private def box27686_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram61_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram61_right : Option (Grid 12) := box27686_12_gram61_rightRows.map Grid.ofRows
private theorem box27686_12_gram61_right_eq : splitChild? row27686Orientation.signs box27686_12_gram61_run0 0 0 1 10 (43329746641927) true = box27686_12_gram61_right := by decide +kernel

private def box27686_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram61_left.bind (run row27686Orientation.signs 21 0x987387a19740981091a487a380a3a98380919741a341a04198314031a07391434371437575a154a1a471))).map Grid.toRows)
private def box27686_12_gram62_run0 : Option (Grid 12) := box27686_12_gram62_run0Rows.map Grid.ofRows
private theorem box27686_12_gram62_run0_eq : (box27686_12_gram61_left.bind (run row27686Orientation.signs 21 0x987387a19740981091a487a380a3a98380919741a341a04198314031a07391434371437575a154a1a471)) = box27686_12_gram62_run0 := by decide +kernel

private theorem box27686_12_gram62_run : box27686_12_gram61_left.bind (run row27686Orientation.signs 21 0x987387a19740981091a487a380a3a98380919741a341a04198314031a07391434371437575a154a1a471) = box27686_12_gram62_run0 :=
  box27686_12_gram62_run0_eq

def box27686_12_gram62 : Tree 12 := .close 21 0x987387a19740981091a487a380a3a98380919741a341a04198314031a07391434371437575a154a1a471
private theorem box27686_12_gram62_checked : box27686_12_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram62_run (by decide +kernel)

private def box27686_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram61_right.bind (run row27686Orientation.signs 17 0x987387a19740981087a380a39741a341a0414031914343714375a07375a154a1a471))).map Grid.toRows)
private def box27686_12_gram63_run0 : Option (Grid 12) := box27686_12_gram63_run0Rows.map Grid.ofRows
private theorem box27686_12_gram63_run0_eq : (box27686_12_gram61_right.bind (run row27686Orientation.signs 17 0x987387a19740981087a380a39741a341a0414031914343714375a07375a154a1a471)) = box27686_12_gram63_run0 := by decide +kernel

private theorem box27686_12_gram63_run : box27686_12_gram61_right.bind (run row27686Orientation.signs 17 0x987387a19740981087a380a39741a341a0414031914343714375a07375a154a1a471) = box27686_12_gram63_run0 :=
  box27686_12_gram63_run0_eq

def box27686_12_gram63 : Tree 12 := .close 17 0x987387a19740981087a380a39741a341a0414031914343714375a07375a154a1a471
private theorem box27686_12_gram63_checked : box27686_12_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram63_run (by decide +kernel)

def box27686_12_gram61 : Tree 12 := .split 1 0x7031 1 10 (43329746641927) box27686_12_gram62 box27686_12_gram63
private theorem box27686_12_gram61_checked : box27686_12_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram61_run box27686_12_gram61_left_eq box27686_12_gram61_right_eq box27686_12_gram62_checked box27686_12_gram63_checked

def box27686_12_gram59 : Tree 12 := .split 0 0x0 1 7 (-136392300865727) box27686_12_gram60 box27686_12_gram61
private theorem box27686_12_gram59_checked : box27686_12_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram59_run box27686_12_gram59_left_eq box27686_12_gram59_right_eq box27686_12_gram60_checked box27686_12_gram61_checked

private theorem box27686_12_gram64_run : box27686_12_gram58_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram58_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram58_right

private def box27686_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram58_right 0 0 1 7 (-136392300865727) false).map Grid.toRows)
private def box27686_12_gram64_left : Option (Grid 12) := box27686_12_gram64_leftRows.map Grid.ofRows
private theorem box27686_12_gram64_left_eq : splitChild? row27686Orientation.signs box27686_12_gram58_right 0 0 1 7 (-136392300865727) false = box27686_12_gram64_left := by decide +kernel

private def box27686_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram58_right 0 0 1 7 (-136392300865727) true).map Grid.toRows)
private def box27686_12_gram64_right : Option (Grid 12) := box27686_12_gram64_rightRows.map Grid.ofRows
private theorem box27686_12_gram64_right_eq : splitChild? row27686Orientation.signs box27686_12_gram58_right 0 0 1 7 (-136392300865727) true = box27686_12_gram64_right := by decide +kernel

private def box27686_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram64_left.bind (run row27686Orientation.signs 18 0x637097406320321060979173217390737653437143709740632075a1a471327197417031))).map Grid.toRows)
private def box27686_12_gram65_run0 : Option (Grid 12) := box27686_12_gram65_run0Rows.map Grid.ofRows
private theorem box27686_12_gram65_run0_eq : (box27686_12_gram64_left.bind (run row27686Orientation.signs 18 0x637097406320321060979173217390737653437143709740632075a1a471327197417031)) = box27686_12_gram65_run0 := by decide +kernel

private theorem box27686_12_gram65_run : box27686_12_gram64_left.bind (run row27686Orientation.signs 18 0x637097406320321060979173217390737653437143709740632075a1a471327197417031) = box27686_12_gram65_run0 :=
  box27686_12_gram65_run0_eq

private def box27686_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram65_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram65_left : Option (Grid 12) := box27686_12_gram65_leftRows.map Grid.ofRows
private theorem box27686_12_gram65_left_eq : splitChild? row27686Orientation.signs box27686_12_gram65_run0 0 0 1 10 (43329746641927) false = box27686_12_gram65_left := by decide +kernel

private def box27686_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram65_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram65_right : Option (Grid 12) := box27686_12_gram65_rightRows.map Grid.ofRows
private theorem box27686_12_gram65_right_eq : splitChild? row27686Orientation.signs box27686_12_gram65_run0 0 0 1 10 (43329746641927) true = box27686_12_gram65_right := by decide +kernel

private def box27686_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram65_left.bind (run row27686Orientation.signs 25 0x73a88793986386a1a6516370639761a5a6759673617375637653a3415341637063976097637596737653637275a154a1a471))).map Grid.toRows)
private def box27686_12_gram66_run0 : Option (Grid 12) := box27686_12_gram66_run0Rows.map Grid.ofRows
private theorem box27686_12_gram66_run0_eq : (box27686_12_gram65_left.bind (run row27686Orientation.signs 25 0x73a88793986386a1a6516370639761a5a6759673617375637653a3415341637063976097637596737653637275a154a1a471)) = box27686_12_gram66_run0 := by decide +kernel

private theorem box27686_12_gram66_run : box27686_12_gram65_left.bind (run row27686Orientation.signs 25 0x73a88793986386a1a6516370639761a5a6759673617375637653a3415341637063976097637596737653637275a154a1a471) = box27686_12_gram66_run0 :=
  box27686_12_gram66_run0_eq

def box27686_12_gram66 : Tree 12 := .close 25 0x73a88793986386a1a6516370639761a5a6759673617375637653a3415341637063976097637596737653637275a154a1a471
private theorem box27686_12_gram66_checked : box27686_12_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram66_run (by decide +kernel)

private def box27686_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_12_gram67_run0 : Option (Grid 12) := box27686_12_gram67_run0Rows.map Grid.ofRows
private theorem box27686_12_gram67_run0_eq : (box27686_12_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_12_gram67_run0 := by decide +kernel

private theorem box27686_12_gram67_run : box27686_12_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_12_gram67_run0 :=
  box27686_12_gram67_run0_eq

def box27686_12_gram67 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_12_gram67_checked : box27686_12_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram67_run (by decide +kernel)

def box27686_12_gram65 : Tree 12 := .split 18 0x637097406320321060979173217390737653437143709740632075a1a471327197417031 1 10 (43329746641927) box27686_12_gram66 box27686_12_gram67
private theorem box27686_12_gram65_checked : box27686_12_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram64_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram65_run box27686_12_gram65_left_eq box27686_12_gram65_right_eq box27686_12_gram66_checked box27686_12_gram67_checked

private def box27686_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031))).map Grid.toRows)
private def box27686_12_gram68_run0 : Option (Grid 12) := box27686_12_gram68_run0Rows.map Grid.ofRows
private theorem box27686_12_gram68_run0_eq : (box27686_12_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031)) = box27686_12_gram68_run0 := by decide +kernel

private theorem box27686_12_gram68_run : box27686_12_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031) = box27686_12_gram68_run0 :=
  box27686_12_gram68_run0_eq

private def box27686_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram68_run0 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram68_left : Option (Grid 12) := box27686_12_gram68_leftRows.map Grid.ofRows
private theorem box27686_12_gram68_left_eq : splitChild? row27686Orientation.signs box27686_12_gram68_run0 0 0 1 10 (43329746641927) false = box27686_12_gram68_left := by decide +kernel

private def box27686_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram68_run0 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram68_right : Option (Grid 12) := box27686_12_gram68_rightRows.map Grid.ofRows
private theorem box27686_12_gram68_right_eq : splitChild? row27686Orientation.signs box27686_12_gram68_run0 0 0 1 10 (43329746641927) true = box27686_12_gram68_right := by decide +kernel

private def box27686_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_12_gram69_run0 : Option (Grid 12) := box27686_12_gram69_run0Rows.map Grid.ofRows
private theorem box27686_12_gram69_run0_eq : (box27686_12_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_12_gram69_run0 := by decide +kernel

private theorem box27686_12_gram69_run : box27686_12_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_12_gram69_run0 :=
  box27686_12_gram69_run0_eq

private def box27686_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram69_run0 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram69_left : Option (Grid 12) := box27686_12_gram69_leftRows.map Grid.ofRows
private theorem box27686_12_gram69_left_eq : splitChild? row27686Orientation.signs box27686_12_gram69_run0 0 0 3 7 (2293395587369) false = box27686_12_gram69_left := by decide +kernel

private def box27686_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram69_run0 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram69_right : Option (Grid 12) := box27686_12_gram69_rightRows.map Grid.ofRows
private theorem box27686_12_gram69_right_eq : splitChild? row27686Orientation.signs box27686_12_gram69_run0 0 0 3 7 (2293395587369) true = box27686_12_gram69_right := by decide +kernel

private def box27686_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram69_left.bind (run row27686Orientation.signs 10 0x987387a1987187a39173a3419740a37143717031))).map Grid.toRows)
private def box27686_12_gram70_run0 : Option (Grid 12) := box27686_12_gram70_run0Rows.map Grid.ofRows
private theorem box27686_12_gram70_run0_eq : (box27686_12_gram69_left.bind (run row27686Orientation.signs 10 0x987387a1987187a39173a3419740a37143717031)) = box27686_12_gram70_run0 := by decide +kernel

private theorem box27686_12_gram70_run : box27686_12_gram69_left.bind (run row27686Orientation.signs 10 0x987387a1987187a39173a3419740a37143717031) = box27686_12_gram70_run0 :=
  box27686_12_gram70_run0_eq

def box27686_12_gram70 : Tree 12 := .close 10 0x987387a1987187a39173a3419740a37143717031
private theorem box27686_12_gram70_checked : box27686_12_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram70_run (by decide +kernel)

private def box27686_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram69_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341a37143717031))).map Grid.toRows)
private def box27686_12_gram71_run0 : Option (Grid 12) := box27686_12_gram71_run0Rows.map Grid.ofRows
private theorem box27686_12_gram71_run0_eq : (box27686_12_gram69_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341a37143717031)) = box27686_12_gram71_run0 := by decide +kernel

private theorem box27686_12_gram71_run : box27686_12_gram69_right.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341a37143717031) = box27686_12_gram71_run0 :=
  box27686_12_gram71_run0_eq

def box27686_12_gram71 : Tree 12 := .close 9 0x987387a19871974087a3a341a37143717031
private theorem box27686_12_gram71_checked : box27686_12_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram71_run (by decide +kernel)

def box27686_12_gram69 : Tree 12 := .split 3 0x437575a154a1 3 7 (2293395587369) box27686_12_gram70 box27686_12_gram71
private theorem box27686_12_gram69_checked : box27686_12_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram69_run box27686_12_gram69_left_eq box27686_12_gram69_right_eq box27686_12_gram70_checked box27686_12_gram71_checked

private def box27686_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram68_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371435154a1a471))).map Grid.toRows)
private def box27686_12_gram72_run0 : Option (Grid 12) := box27686_12_gram72_run0Rows.map Grid.ofRows
private theorem box27686_12_gram72_run0_eq : (box27686_12_gram68_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371435154a1a471)) = box27686_12_gram72_run0 := by decide +kernel

private theorem box27686_12_gram72_run : box27686_12_gram68_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371435154a1a471) = box27686_12_gram72_run0 :=
  box27686_12_gram72_run0_eq

def box27686_12_gram72 : Tree 12 := .close 13 0x90839873807387a1974087a39741a34191434371435154a1a471
private theorem box27686_12_gram72_checked : box27686_12_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram72_run (by decide +kernel)

def box27686_12_gram68 : Tree 12 := .split 3 0x547197417031 1 10 (43329746641927) box27686_12_gram69 box27686_12_gram72
private theorem box27686_12_gram68_checked : box27686_12_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram64_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram68_run box27686_12_gram68_left_eq box27686_12_gram68_right_eq box27686_12_gram69_checked box27686_12_gram72_checked

def box27686_12_gram64 : Tree 12 := .split 0 0x0 1 7 (-136392300865727) box27686_12_gram65 box27686_12_gram68
private theorem box27686_12_gram64_checked : box27686_12_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram64_run box27686_12_gram64_left_eq box27686_12_gram64_right_eq box27686_12_gram65_checked box27686_12_gram68_checked

def box27686_12_gram58 : Tree 12 := .split 0 0x0 3 7 (-9700476232996) box27686_12_gram59 box27686_12_gram64
private theorem box27686_12_gram58_checked : box27686_12_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram58_run box27686_12_gram58_left_eq box27686_12_gram58_right_eq box27686_12_gram59_checked box27686_12_gram64_checked

private theorem box27686_12_gram73_run : box27686_12_gram57_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram57_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram57_right

private def box27686_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram57_right 0 0 3 7 (-9700476232996) false).map Grid.toRows)
private def box27686_12_gram73_left : Option (Grid 12) := box27686_12_gram73_leftRows.map Grid.ofRows
private theorem box27686_12_gram73_left_eq : splitChild? row27686Orientation.signs box27686_12_gram57_right 0 0 3 7 (-9700476232996) false = box27686_12_gram73_left := by decide +kernel

private def box27686_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram57_right 0 0 3 7 (-9700476232996) true).map Grid.toRows)
private def box27686_12_gram73_right : Option (Grid 12) := box27686_12_gram73_rightRows.map Grid.ofRows
private theorem box27686_12_gram73_right_eq : splitChild? row27686Orientation.signs box27686_12_gram57_right 0 0 3 7 (-9700476232996) true = box27686_12_gram73_right := by decide +kernel

private theorem box27686_12_gram74_run : box27686_12_gram73_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram73_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram73_left

private def box27686_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram73_left 0 0 1 7 (-136392300865727) false).map Grid.toRows)
private def box27686_12_gram74_left : Option (Grid 12) := box27686_12_gram74_leftRows.map Grid.ofRows
private theorem box27686_12_gram74_left_eq : splitChild? row27686Orientation.signs box27686_12_gram73_left 0 0 1 7 (-136392300865727) false = box27686_12_gram74_left := by decide +kernel

private def box27686_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram73_left 0 0 1 7 (-136392300865727) true).map Grid.toRows)
private def box27686_12_gram74_right : Option (Grid 12) := box27686_12_gram74_rightRows.map Grid.ofRows
private theorem box27686_12_gram74_right_eq : splitChild? row27686Orientation.signs box27686_12_gram73_left 0 0 1 7 (-136392300865727) true = box27686_12_gram74_right := by decide +kernel

private def box27686_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram74_left.bind (run row27686Orientation.signs 17 0x87938091983191739073974091404031a974907343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_12_gram75_run0 : Option (Grid 12) := box27686_12_gram75_run0Rows.map Grid.ofRows
private theorem box27686_12_gram75_run0_eq : (box27686_12_gram74_left.bind (run row27686Orientation.signs 17 0x87938091983191739073974091404031a974907343714351974054a1a47197417031)) = box27686_12_gram75_run0 := by decide +kernel

private theorem box27686_12_gram75_run : box27686_12_gram74_left.bind (run row27686Orientation.signs 17 0x87938091983191739073974091404031a974907343714351974054a1a47197417031) = box27686_12_gram75_run0 :=
  box27686_12_gram75_run0_eq

private def box27686_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram75_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram75_left : Option (Grid 12) := box27686_12_gram75_leftRows.map Grid.ofRows
private theorem box27686_12_gram75_left_eq : splitChild? row27686Orientation.signs box27686_12_gram75_run0 0 0 1 10 (89861023753827) false = box27686_12_gram75_left := by decide +kernel

private def box27686_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram75_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram75_right : Option (Grid 12) := box27686_12_gram75_rightRows.map Grid.ofRows
private theorem box27686_12_gram75_right_eq : splitChild? row27686Orientation.signs box27686_12_gram75_run0 0 0 1 10 (89861023753827) true = box27686_12_gram75_right := by decide +kernel

private def box27686_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram75_left.bind (run row27686Orientation.signs 2 0x73a8a341))).map Grid.toRows)
private def box27686_12_gram76_run0 : Option (Grid 12) := box27686_12_gram76_run0Rows.map Grid.ofRows
private theorem box27686_12_gram76_run0_eq : (box27686_12_gram75_left.bind (run row27686Orientation.signs 2 0x73a8a341)) = box27686_12_gram76_run0 := by decide +kernel

private theorem box27686_12_gram76_run : box27686_12_gram75_left.bind (run row27686Orientation.signs 2 0x73a8a341) = box27686_12_gram76_run0 :=
  box27686_12_gram76_run0_eq

def box27686_12_gram76 : Tree 12 := .close 2 0x73a8a341
private theorem box27686_12_gram76_checked : box27686_12_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram76_run (by decide +kernel)

private def box27686_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram75_right.bind (run row27686Orientation.signs 19 0xa741a490a980981080a990a8a09480a3a983a083a341a041a490a940a983a083a471a341a041))).map Grid.toRows)
private def box27686_12_gram77_run0 : Option (Grid 12) := box27686_12_gram77_run0Rows.map Grid.ofRows
private theorem box27686_12_gram77_run0_eq : (box27686_12_gram75_right.bind (run row27686Orientation.signs 19 0xa741a490a980981080a990a8a09480a3a983a083a341a041a490a940a983a083a471a341a041)) = box27686_12_gram77_run0 := by decide +kernel

private theorem box27686_12_gram77_run : box27686_12_gram75_right.bind (run row27686Orientation.signs 19 0xa741a490a980981080a990a8a09480a3a983a083a341a041a490a940a983a083a471a341a041) = box27686_12_gram77_run0 :=
  box27686_12_gram77_run0_eq

def box27686_12_gram77 : Tree 12 := .close 19 0xa741a490a980981080a990a8a09480a3a983a083a341a041a490a940a983a083a471a341a041
private theorem box27686_12_gram77_checked : box27686_12_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram77_run (by decide +kernel)

def box27686_12_gram75 : Tree 12 := .split 17 0x87938091983191739073974091404031a974907343714351974054a1a47197417031 1 10 (89861023753827) box27686_12_gram76 box27686_12_gram77
private theorem box27686_12_gram75_checked : box27686_12_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram74_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram75_run box27686_12_gram75_left_eq box27686_12_gram75_right_eq box27686_12_gram76_checked box27686_12_gram77_checked

private def box27686_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram74_right.bind (run row27686Orientation.signs 14 0x8091983191739740914040314371a941437575a154a1a47197417031))).map Grid.toRows)
private def box27686_12_gram78_run0 : Option (Grid 12) := box27686_12_gram78_run0Rows.map Grid.ofRows
private theorem box27686_12_gram78_run0_eq : (box27686_12_gram74_right.bind (run row27686Orientation.signs 14 0x8091983191739740914040314371a941437575a154a1a47197417031)) = box27686_12_gram78_run0 := by decide +kernel

private theorem box27686_12_gram78_run : box27686_12_gram74_right.bind (run row27686Orientation.signs 14 0x8091983191739740914040314371a941437575a154a1a47197417031) = box27686_12_gram78_run0 :=
  box27686_12_gram78_run0_eq

private def box27686_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram78_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram78_left : Option (Grid 12) := box27686_12_gram78_leftRows.map Grid.ofRows
private theorem box27686_12_gram78_left_eq : splitChild? row27686Orientation.signs box27686_12_gram78_run0 0 0 1 10 (89861023753827) false = box27686_12_gram78_left := by decide +kernel

private def box27686_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram78_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram78_right : Option (Grid 12) := box27686_12_gram78_rightRows.map Grid.ofRows
private theorem box27686_12_gram78_right_eq : splitChild? row27686Orientation.signs box27686_12_gram78_run0 0 0 1 10 (89861023753827) true = box27686_12_gram78_right := by decide +kernel

private def box27686_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram78_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_12_gram79_run0 : Option (Grid 12) := box27686_12_gram79_run0Rows.map Grid.ofRows
private theorem box27686_12_gram79_run0_eq : (box27686_12_gram78_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_12_gram79_run0 := by decide +kernel

private theorem box27686_12_gram79_run : box27686_12_gram78_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_12_gram79_run0 :=
  box27686_12_gram79_run0_eq

def box27686_12_gram79 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_12_gram79_checked : box27686_12_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram78_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram79_run (by decide +kernel)

private def box27686_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram78_right.bind (run row27686Orientation.signs 16 0x81748493987397a187a1987187a3a983a341a490a983a083a971a471a341a041))).map Grid.toRows)
private def box27686_12_gram80_run0 : Option (Grid 12) := box27686_12_gram80_run0Rows.map Grid.ofRows
private theorem box27686_12_gram80_run0_eq : (box27686_12_gram78_right.bind (run row27686Orientation.signs 16 0x81748493987397a187a1987187a3a983a341a490a983a083a971a471a341a041)) = box27686_12_gram80_run0 := by decide +kernel

private theorem box27686_12_gram80_run : box27686_12_gram78_right.bind (run row27686Orientation.signs 16 0x81748493987397a187a1987187a3a983a341a490a983a083a971a471a341a041) = box27686_12_gram80_run0 :=
  box27686_12_gram80_run0_eq

def box27686_12_gram80 : Tree 12 := .close 16 0x81748493987397a187a1987187a3a983a341a490a983a083a971a471a341a041
private theorem box27686_12_gram80_checked : box27686_12_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram80_run (by decide +kernel)

def box27686_12_gram78 : Tree 12 := .split 14 0x8091983191739740914040314371a941437575a154a1a47197417031 1 10 (89861023753827) box27686_12_gram79 box27686_12_gram80
private theorem box27686_12_gram78_checked : box27686_12_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram74_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram78_run box27686_12_gram78_left_eq box27686_12_gram78_right_eq box27686_12_gram79_checked box27686_12_gram80_checked

def box27686_12_gram74 : Tree 12 := .split 0 0x0 1 7 (-136392300865727) box27686_12_gram75 box27686_12_gram78
private theorem box27686_12_gram74_checked : box27686_12_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram74_run box27686_12_gram74_left_eq box27686_12_gram74_right_eq box27686_12_gram75_checked box27686_12_gram78_checked

private theorem box27686_12_gram81_run : box27686_12_gram73_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram73_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram73_right

private def box27686_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram73_right 0 0 1 7 (-136392300865727) false).map Grid.toRows)
private def box27686_12_gram81_left : Option (Grid 12) := box27686_12_gram81_leftRows.map Grid.ofRows
private theorem box27686_12_gram81_left_eq : splitChild? row27686Orientation.signs box27686_12_gram73_right 0 0 1 7 (-136392300865727) false = box27686_12_gram81_left := by decide +kernel

private def box27686_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram73_right 0 0 1 7 (-136392300865727) true).map Grid.toRows)
private def box27686_12_gram81_right : Option (Grid 12) := box27686_12_gram81_rightRows.map Grid.ofRows
private theorem box27686_12_gram81_right_eq : splitChild? row27686Orientation.signs box27686_12_gram73_right 0 0 1 7 (-136392300865727) true = box27686_12_gram81_right := by decide +kernel

private def box27686_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram81_left.bind (run row27686Orientation.signs 8 0x91734371a94143709740a47197417031))).map Grid.toRows)
private def box27686_12_gram82_run0 : Option (Grid 12) := box27686_12_gram82_run0Rows.map Grid.ofRows
private theorem box27686_12_gram82_run0_eq : (box27686_12_gram81_left.bind (run row27686Orientation.signs 8 0x91734371a94143709740a47197417031)) = box27686_12_gram82_run0 := by decide +kernel

private theorem box27686_12_gram82_run : box27686_12_gram81_left.bind (run row27686Orientation.signs 8 0x91734371a94143709740a47197417031) = box27686_12_gram82_run0 :=
  box27686_12_gram82_run0_eq

private def box27686_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram82_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram82_left : Option (Grid 12) := box27686_12_gram82_leftRows.map Grid.ofRows
private theorem box27686_12_gram82_left_eq : splitChild? row27686Orientation.signs box27686_12_gram82_run0 0 0 1 10 (89861023753827) false = box27686_12_gram82_left := by decide +kernel

private def box27686_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram82_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram82_right : Option (Grid 12) := box27686_12_gram82_rightRows.map Grid.ofRows
private theorem box27686_12_gram82_right_eq : splitChild? row27686Orientation.signs box27686_12_gram82_run0 0 0 1 10 (89861023753827) true = box27686_12_gram82_right := by decide +kernel

private def box27686_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram82_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_12_gram83_run0 : Option (Grid 12) := box27686_12_gram83_run0Rows.map Grid.ofRows
private theorem box27686_12_gram83_run0_eq : (box27686_12_gram82_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_12_gram83_run0 := by decide +kernel

private theorem box27686_12_gram83_run : box27686_12_gram82_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_12_gram83_run0 :=
  box27686_12_gram83_run0_eq

def box27686_12_gram83 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_12_gram83_checked : box27686_12_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram83_run (by decide +kernel)

private def box27686_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram82_right.bind (run row27686Orientation.signs 5 0x87a3a471a051a341a041))).map Grid.toRows)
private def box27686_12_gram84_run0 : Option (Grid 12) := box27686_12_gram84_run0Rows.map Grid.ofRows
private theorem box27686_12_gram84_run0_eq : (box27686_12_gram82_right.bind (run row27686Orientation.signs 5 0x87a3a471a051a341a041)) = box27686_12_gram84_run0 := by decide +kernel

private theorem box27686_12_gram84_run : box27686_12_gram82_right.bind (run row27686Orientation.signs 5 0x87a3a471a051a341a041) = box27686_12_gram84_run0 :=
  box27686_12_gram84_run0_eq

private def box27686_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram84_run0 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram84_left : Option (Grid 12) := box27686_12_gram84_leftRows.map Grid.ofRows
private theorem box27686_12_gram84_left_eq : splitChild? row27686Orientation.signs box27686_12_gram84_run0 0 0 3 7 (2293395587369) false = box27686_12_gram84_left := by decide +kernel

private def box27686_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram84_run0 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram84_right : Option (Grid 12) := box27686_12_gram84_rightRows.map Grid.ofRows
private theorem box27686_12_gram84_right_eq : splitChild? row27686Orientation.signs box27686_12_gram84_run0 0 0 3 7 (2293395587369) true = box27686_12_gram84_right := by decide +kernel

private def box27686_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram84_left.bind (run row27686Orientation.signs 14 0xa097a094a983a341a04140319870a940974087a39073807343717031))).map Grid.toRows)
private def box27686_12_gram85_run0 : Option (Grid 12) := box27686_12_gram85_run0Rows.map Grid.ofRows
private theorem box27686_12_gram85_run0_eq : (box27686_12_gram84_left.bind (run row27686Orientation.signs 14 0xa097a094a983a341a04140319870a940974087a39073807343717031)) = box27686_12_gram85_run0 := by decide +kernel

private theorem box27686_12_gram85_run : box27686_12_gram84_left.bind (run row27686Orientation.signs 14 0xa097a094a983a341a04140319870a940974087a39073807343717031) = box27686_12_gram85_run0 :=
  box27686_12_gram85_run0_eq

def box27686_12_gram85 : Tree 12 := .close 14 0xa097a094a983a341a04140319870a940974087a39073807343717031
private theorem box27686_12_gram85_checked : box27686_12_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram84_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram85_run (by decide +kernel)

private def box27686_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram84_right.bind (run row27686Orientation.signs 10 0xa094a983a073a341987097409073807343717031))).map Grid.toRows)
private def box27686_12_gram86_run0 : Option (Grid 12) := box27686_12_gram86_run0Rows.map Grid.ofRows
private theorem box27686_12_gram86_run0_eq : (box27686_12_gram84_right.bind (run row27686Orientation.signs 10 0xa094a983a073a341987097409073807343717031)) = box27686_12_gram86_run0 := by decide +kernel

private theorem box27686_12_gram86_run : box27686_12_gram84_right.bind (run row27686Orientation.signs 10 0xa094a983a073a341987097409073807343717031) = box27686_12_gram86_run0 :=
  box27686_12_gram86_run0_eq

def box27686_12_gram86 : Tree 12 := .close 10 0xa094a983a073a341987097409073807343717031
private theorem box27686_12_gram86_checked : box27686_12_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram86_run (by decide +kernel)

def box27686_12_gram84 : Tree 12 := .split 5 0x87a3a471a051a341a041 3 7 (2293395587369) box27686_12_gram85 box27686_12_gram86
private theorem box27686_12_gram84_checked : box27686_12_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram82_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram84_run box27686_12_gram84_left_eq box27686_12_gram84_right_eq box27686_12_gram85_checked box27686_12_gram86_checked

def box27686_12_gram82 : Tree 12 := .split 8 0x91734371a94143709740a47197417031 1 10 (89861023753827) box27686_12_gram83 box27686_12_gram84
private theorem box27686_12_gram82_checked : box27686_12_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram81_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram82_run box27686_12_gram82_left_eq box27686_12_gram82_right_eq box27686_12_gram83_checked box27686_12_gram84_checked

private def box27686_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram81_right.bind (run row27686Orientation.signs 10 0x974097414031914343714351a94154a1a4717031))).map Grid.toRows)
private def box27686_12_gram87_run0 : Option (Grid 12) := box27686_12_gram87_run0Rows.map Grid.ofRows
private theorem box27686_12_gram87_run0_eq : (box27686_12_gram81_right.bind (run row27686Orientation.signs 10 0x974097414031914343714351a94154a1a4717031)) = box27686_12_gram87_run0 := by decide +kernel

private theorem box27686_12_gram87_run : box27686_12_gram81_right.bind (run row27686Orientation.signs 10 0x974097414031914343714351a94154a1a4717031) = box27686_12_gram87_run0 :=
  box27686_12_gram87_run0_eq

private def box27686_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram87_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram87_left : Option (Grid 12) := box27686_12_gram87_leftRows.map Grid.ofRows
private theorem box27686_12_gram87_left_eq : splitChild? row27686Orientation.signs box27686_12_gram87_run0 0 0 1 10 (89861023753827) false = box27686_12_gram87_left := by decide +kernel

private def box27686_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram87_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram87_right : Option (Grid 12) := box27686_12_gram87_rightRows.map Grid.ofRows
private theorem box27686_12_gram87_right_eq : splitChild? row27686Orientation.signs box27686_12_gram87_run0 0 0 1 10 (89861023753827) true = box27686_12_gram87_right := by decide +kernel

private def box27686_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram87_left.bind (run row27686Orientation.signs 9 0x87418490981084a78493807387a187a3a341))).map Grid.toRows)
private def box27686_12_gram88_run0 : Option (Grid 12) := box27686_12_gram88_run0Rows.map Grid.ofRows
private theorem box27686_12_gram88_run0_eq : (box27686_12_gram87_left.bind (run row27686Orientation.signs 9 0x87418490981084a78493807387a187a3a341)) = box27686_12_gram88_run0 := by decide +kernel

private theorem box27686_12_gram88_run : box27686_12_gram87_left.bind (run row27686Orientation.signs 9 0x87418490981084a78493807387a187a3a341) = box27686_12_gram88_run0 :=
  box27686_12_gram88_run0_eq

def box27686_12_gram88 : Tree 12 := .close 9 0x87418490981084a78493807387a187a3a341
private theorem box27686_12_gram88_checked : box27686_12_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram87_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram88_run (by decide +kernel)

private def box27686_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram87_right.bind (run row27686Orientation.signs 5 0xa341a041504154a1a471))).map Grid.toRows)
private def box27686_12_gram89_run0 : Option (Grid 12) := box27686_12_gram89_run0Rows.map Grid.ofRows
private theorem box27686_12_gram89_run0_eq : (box27686_12_gram87_right.bind (run row27686Orientation.signs 5 0xa341a041504154a1a471)) = box27686_12_gram89_run0 := by decide +kernel

private theorem box27686_12_gram89_run : box27686_12_gram87_right.bind (run row27686Orientation.signs 5 0xa341a041504154a1a471) = box27686_12_gram89_run0 :=
  box27686_12_gram89_run0_eq

private def box27686_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram89_run0 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram89_left : Option (Grid 12) := box27686_12_gram89_leftRows.map Grid.ofRows
private theorem box27686_12_gram89_left_eq : splitChild? row27686Orientation.signs box27686_12_gram89_run0 0 0 3 7 (2293395587369) false = box27686_12_gram89_left := by decide +kernel

private def box27686_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram89_run0 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram89_right : Option (Grid 12) := box27686_12_gram89_rightRows.map Grid.ofRows
private theorem box27686_12_gram89_right_eq : splitChild? row27686Orientation.signs box27686_12_gram89_run0 0 0 3 7 (2293395587369) true = box27686_12_gram89_right := by decide +kernel

private def box27686_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram89_left.bind (run row27686Orientation.signs 10 0x73a8879398719740914087a391739073a3717031))).map Grid.toRows)
private def box27686_12_gram90_run0 : Option (Grid 12) := box27686_12_gram90_run0Rows.map Grid.ofRows
private theorem box27686_12_gram90_run0_eq : (box27686_12_gram89_left.bind (run row27686Orientation.signs 10 0x73a8879398719740914087a391739073a3717031)) = box27686_12_gram90_run0 := by decide +kernel

private theorem box27686_12_gram90_run : box27686_12_gram89_left.bind (run row27686Orientation.signs 10 0x73a8879398719740914087a391739073a3717031) = box27686_12_gram90_run0 :=
  box27686_12_gram90_run0_eq

def box27686_12_gram90 : Tree 12 := .close 10 0x73a8879398719740914087a391739073a3717031
private theorem box27686_12_gram90_checked : box27686_12_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram89_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram90_run (by decide +kernel)

private def box27686_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram89_right.bind (run row27686Orientation.signs 24 0xa09790a4a094a983a073a341a490a9409840974084a787938493a983907380739871a051974087a391739073a3717031))).map Grid.toRows)
private def box27686_12_gram91_run0 : Option (Grid 12) := box27686_12_gram91_run0Rows.map Grid.ofRows
private theorem box27686_12_gram91_run0_eq : (box27686_12_gram89_right.bind (run row27686Orientation.signs 24 0xa09790a4a094a983a073a341a490a9409840974084a787938493a983907380739871a051974087a391739073a3717031)) = box27686_12_gram91_run0 := by decide +kernel

private theorem box27686_12_gram91_run : box27686_12_gram89_right.bind (run row27686Orientation.signs 24 0xa09790a4a094a983a073a341a490a9409840974084a787938493a983907380739871a051974087a391739073a3717031) = box27686_12_gram91_run0 :=
  box27686_12_gram91_run0_eq

def box27686_12_gram91 : Tree 12 := .close 24 0xa09790a4a094a983a073a341a490a9409840974084a787938493a983907380739871a051974087a391739073a3717031
private theorem box27686_12_gram91_checked : box27686_12_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram89_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram91_run (by decide +kernel)

def box27686_12_gram89 : Tree 12 := .split 5 0xa341a041504154a1a471 3 7 (2293395587369) box27686_12_gram90 box27686_12_gram91
private theorem box27686_12_gram89_checked : box27686_12_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram87_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram89_run box27686_12_gram89_left_eq box27686_12_gram89_right_eq box27686_12_gram90_checked box27686_12_gram91_checked

def box27686_12_gram87 : Tree 12 := .split 10 0x974097414031914343714351a94154a1a4717031 1 10 (89861023753827) box27686_12_gram88 box27686_12_gram89
private theorem box27686_12_gram87_checked : box27686_12_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram81_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram87_run box27686_12_gram87_left_eq box27686_12_gram87_right_eq box27686_12_gram88_checked box27686_12_gram89_checked

def box27686_12_gram81 : Tree 12 := .split 0 0x0 1 7 (-136392300865727) box27686_12_gram82 box27686_12_gram87
private theorem box27686_12_gram81_checked : box27686_12_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram73_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram81_run box27686_12_gram81_left_eq box27686_12_gram81_right_eq box27686_12_gram82_checked box27686_12_gram87_checked

def box27686_12_gram73 : Tree 12 := .split 0 0x0 3 7 (-9700476232996) box27686_12_gram74 box27686_12_gram81
private theorem box27686_12_gram73_checked : box27686_12_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram73_run box27686_12_gram73_left_eq box27686_12_gram73_right_eq box27686_12_gram74_checked box27686_12_gram81_checked

def box27686_12_gram57 : Tree 12 := .split 0 0x0 1 10 (66595385197877) box27686_12_gram58 box27686_12_gram73
private theorem box27686_12_gram57_checked : box27686_12_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram57_run box27686_12_gram57_left_eq box27686_12_gram57_right_eq box27686_12_gram58_checked box27686_12_gram73_checked

def box27686_12_gram45 : Tree 12 := .split 0 0x0 1 7 (-159657939421677) box27686_12_gram46 box27686_12_gram57
theorem box27686_12_gram45_checked : box27686_12_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram45_run box27686_12_gram45_left_eq box27686_12_gram45_right_eq box27686_12_gram46_checked box27686_12_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
