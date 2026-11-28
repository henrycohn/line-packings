module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

/-! # Gram checks for row 18909 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_0_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram148_left.bind (run row18909Orientation.signs 3 0x659392539532))).map Grid.toRows)
private def box18909_0_gram149_run0 : Option (Grid 12) := box18909_0_gram149_run0Rows.map Grid.ofRows
private theorem box18909_0_gram149_run0_eq : (box18909_0_gram148_left.bind (run row18909Orientation.signs 3 0x659392539532)) = box18909_0_gram149_run0 := by decide +kernel

private theorem box18909_0_gram149_run : box18909_0_gram148_left.bind (run row18909Orientation.signs 3 0x659392539532) = box18909_0_gram149_run0 :=
  box18909_0_gram149_run0_eq

private def box18909_0_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram149_run0 0 0 5 9 (163529701016808) false).map Grid.toRows)
private def box18909_0_gram149_left : Option (Grid 12) := box18909_0_gram149_leftRows.map Grid.ofRows
private theorem box18909_0_gram149_left_eq : splitChild? row18909Orientation.signs box18909_0_gram149_run0 0 0 5 9 (163529701016808) false = box18909_0_gram149_left := by decide +kernel

private def box18909_0_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram149_run0 0 0 5 9 (163529701016808) true).map Grid.toRows)
private def box18909_0_gram149_right : Option (Grid 12) := box18909_0_gram149_rightRows.map Grid.ofRows
private theorem box18909_0_gram149_right_eq : splitChild? row18909Orientation.signs box18909_0_gram149_run0 0 0 5 9 (163529701016808) true = box18909_0_gram149_right := by decide +kernel

private def box18909_0_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram149_left.bind (run row18909Orientation.signs 3 0xa19570939051))).map Grid.toRows)
private def box18909_0_gram150_run0 : Option (Grid 12) := box18909_0_gram150_run0Rows.map Grid.ofRows
private theorem box18909_0_gram150_run0_eq : (box18909_0_gram149_left.bind (run row18909Orientation.signs 3 0xa19570939051)) = box18909_0_gram150_run0 := by decide +kernel

private theorem box18909_0_gram150_run : box18909_0_gram149_left.bind (run row18909Orientation.signs 3 0xa19570939051) = box18909_0_gram150_run0 :=
  box18909_0_gram150_run0_eq

private def box18909_0_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram150_run0 0 0 1 9 (108831982392899) false).map Grid.toRows)
private def box18909_0_gram150_left : Option (Grid 12) := box18909_0_gram150_leftRows.map Grid.ofRows
private theorem box18909_0_gram150_left_eq : splitChild? row18909Orientation.signs box18909_0_gram150_run0 0 0 1 9 (108831982392899) false = box18909_0_gram150_left := by decide +kernel

private def box18909_0_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram150_run0 0 0 1 9 (108831982392899) true).map Grid.toRows)
private def box18909_0_gram150_right : Option (Grid 12) := box18909_0_gram150_rightRows.map Grid.ofRows
private theorem box18909_0_gram150_right_eq : splitChild? row18909Orientation.signs box18909_0_gram150_run0 0 0 1 9 (108831982392899) true = box18909_0_gram150_right := by decide +kernel

private def box18909_0_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram150_left.bind (run row18909Orientation.signs 20 0xa951a031a397a195a093a073a352a291a971a951a397a195a971a471a951a19575917491a9719051))).map Grid.toRows)
private def box18909_0_gram151_run0 : Option (Grid 12) := box18909_0_gram151_run0Rows.map Grid.ofRows
private theorem box18909_0_gram151_run0_eq : (box18909_0_gram150_left.bind (run row18909Orientation.signs 20 0xa951a031a397a195a093a073a352a291a971a951a397a195a971a471a951a19575917491a9719051)) = box18909_0_gram151_run0 := by decide +kernel

private theorem box18909_0_gram151_run : box18909_0_gram150_left.bind (run row18909Orientation.signs 20 0xa951a031a397a195a093a073a352a291a971a951a397a195a971a471a951a19575917491a9719051) = box18909_0_gram151_run0 :=
  box18909_0_gram151_run0_eq

private def box18909_0_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram151_run0 0 0 3 9 (-85065168438236) false).map Grid.toRows)
private def box18909_0_gram151_left : Option (Grid 12) := box18909_0_gram151_leftRows.map Grid.ofRows
private theorem box18909_0_gram151_left_eq : splitChild? row18909Orientation.signs box18909_0_gram151_run0 0 0 3 9 (-85065168438236) false = box18909_0_gram151_left := by decide +kernel

private def box18909_0_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram151_run0 0 0 3 9 (-85065168438236) true).map Grid.toRows)
private def box18909_0_gram151_right : Option (Grid 12) := box18909_0_gram151_rightRows.map Grid.ofRows
private theorem box18909_0_gram151_right_eq : splitChild? row18909Orientation.signs box18909_0_gram151_run0 0 0 3 9 (-85065168438236) true = box18909_0_gram151_right := by decide +kernel

private def box18909_0_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram151_left.bind (run row18909Orientation.signs 6 0x10a3a352a052a231a031a397))).map Grid.toRows)
private def box18909_0_gram152_run0 : Option (Grid 12) := box18909_0_gram152_run0Rows.map Grid.ofRows
private theorem box18909_0_gram152_run0_eq : (box18909_0_gram151_left.bind (run row18909Orientation.signs 6 0x10a3a352a052a231a031a397)) = box18909_0_gram152_run0 := by decide +kernel

private theorem box18909_0_gram152_run : box18909_0_gram151_left.bind (run row18909Orientation.signs 6 0x10a3a352a052a231a031a397) = box18909_0_gram152_run0 :=
  box18909_0_gram152_run0_eq

def box18909_0_gram152 : Tree 12 := .close 6 0x10a3a352a052a231a031a397
private theorem box18909_0_gram152_checked : box18909_0_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram151_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram152_run (by decide +kernel)

private def box18909_0_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram151_right.bind (run row18909Orientation.signs 17 0xa052a271a480a84072a57293a05275a1a4917291a97172517593a293819371939253))).map Grid.toRows)
private def box18909_0_gram153_run0 : Option (Grid 12) := box18909_0_gram153_run0Rows.map Grid.ofRows
private theorem box18909_0_gram153_run0_eq : (box18909_0_gram151_right.bind (run row18909Orientation.signs 17 0xa052a271a480a84072a57293a05275a1a4917291a97172517593a293819371939253)) = box18909_0_gram153_run0 := by decide +kernel

private theorem box18909_0_gram153_run : box18909_0_gram151_right.bind (run row18909Orientation.signs 17 0xa052a271a480a84072a57293a05275a1a4917291a97172517593a293819371939253) = box18909_0_gram153_run0 :=
  box18909_0_gram153_run0_eq

private def box18909_0_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram153_run0 0 0 5 9 (144501456535328) false).map Grid.toRows)
private def box18909_0_gram153_left : Option (Grid 12) := box18909_0_gram153_leftRows.map Grid.ofRows
private theorem box18909_0_gram153_left_eq : splitChild? row18909Orientation.signs box18909_0_gram153_run0 0 0 5 9 (144501456535328) false = box18909_0_gram153_left := by decide +kernel

private def box18909_0_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram153_run0 0 0 5 9 (144501456535328) true).map Grid.toRows)
private def box18909_0_gram153_right : Option (Grid 12) := box18909_0_gram153_rightRows.map Grid.ofRows
private theorem box18909_0_gram153_right_eq : splitChild? row18909Orientation.signs box18909_0_gram153_run0 0 0 5 9 (144501456535328) true = box18909_0_gram153_right := by decide +kernel

private def box18909_0_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram153_left.bind (run row18909Orientation.signs 32 0xb084b4a3b073b0626052b7a160a140a1a691b271a0315031b3a8a3975397a1956194b184b7a3b4a364536152653275a143a1a491a971a9516390a840a310b3a8b1a5a495a39563954395a195a95354919051a480a840))).map Grid.toRows)
private def box18909_0_gram154_run0 : Option (Grid 12) := box18909_0_gram154_run0Rows.map Grid.ofRows
private theorem box18909_0_gram154_run0_eq : (box18909_0_gram153_left.bind (run row18909Orientation.signs 32 0xb084b4a3b073b0626052b7a160a140a1a691b271a0315031b3a8a3975397a1956194b184b7a3b4a364536152653275a143a1a491a971a9516390a840a310b3a8b1a5a495a39563954395a195a95354919051a480a840)) = box18909_0_gram154_run0 := by decide +kernel

private def box18909_0_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram154_run0.bind (run row18909Orientation.signs 11 0xb084b4a3b073b0626052b7a160a140a1a691b271a031))).map Grid.toRows)
private def box18909_0_gram154_run32 : Option (Grid 12) := box18909_0_gram154_run32Rows.map Grid.ofRows
private theorem box18909_0_gram154_run32_eq : (box18909_0_gram154_run0.bind (run row18909Orientation.signs 11 0xb084b4a3b073b0626052b7a160a140a1a691b271a031)) = box18909_0_gram154_run32 := by decide +kernel

private theorem box18909_0_gram154_run : box18909_0_gram153_left.bind (run row18909Orientation.signs 43 0xb084b4a3b073b0626052b7a160a140a1a691b271a0315031b3a8a3975397a1956194b184b7a3b4a364536152653275a143a1a491a971a9516390a840a310b3a8b1a5a495a39563954395a195a95354919051a480a840) = box18909_0_gram154_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0xb084b4a3b073b0626052b7a160a140a1a691b271a0315031b3a8a3975397a1956194b184b7a3b4a364536152653275a143a1a491a971a9516390a840a310b3a8b1a5a495a39563954395a195a95354919051a480a840 box18909_0_gram154_run0_eq (box18909_0_gram154_run32_eq)

def box18909_0_gram154 : Tree 12 := .close 43 0xb084b4a3b073b0626052b7a160a140a1a691b271a0315031b3a8a3975397a1956194b184b7a3b4a364536152653275a143a1a491a971a9516390a840a310b3a8b1a5a495a39563954395a195a95354919051a480a840
private theorem box18909_0_gram154_checked : box18909_0_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram153_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram154_run (by decide +kernel)

private def box18909_0_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram153_right.bind (run row18909Orientation.signs 7 0x10a3a352a052a271a397a195a951))).map Grid.toRows)
private def box18909_0_gram155_run0 : Option (Grid 12) := box18909_0_gram155_run0Rows.map Grid.ofRows
private theorem box18909_0_gram155_run0_eq : (box18909_0_gram153_right.bind (run row18909Orientation.signs 7 0x10a3a352a052a271a397a195a951)) = box18909_0_gram155_run0 := by decide +kernel

private theorem box18909_0_gram155_run : box18909_0_gram153_right.bind (run row18909Orientation.signs 7 0x10a3a352a052a271a397a195a951) = box18909_0_gram155_run0 :=
  box18909_0_gram155_run0_eq

def box18909_0_gram155 : Tree 12 := .close 7 0x10a3a352a052a271a397a195a951
private theorem box18909_0_gram155_checked : box18909_0_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram153_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram155_run (by decide +kernel)

def box18909_0_gram153 : Tree 12 := .split 17 0xa052a271a480a84072a57293a05275a1a4917291a97172517593a293819371939253 5 9 (144501456535328) box18909_0_gram154 box18909_0_gram155
private theorem box18909_0_gram153_checked : box18909_0_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram151_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram153_run box18909_0_gram153_left_eq box18909_0_gram153_right_eq box18909_0_gram154_checked box18909_0_gram155_checked

def box18909_0_gram151 : Tree 12 := .split 20 0xa951a031a397a195a093a073a352a291a971a951a397a195a971a471a951a19575917491a9719051 3 9 (-85065168438236) box18909_0_gram152 box18909_0_gram153
private theorem box18909_0_gram151_checked : box18909_0_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram150_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram151_run box18909_0_gram151_left_eq box18909_0_gram151_right_eq box18909_0_gram152_checked box18909_0_gram153_checked

private def box18909_0_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram150_right.bind (run row18909Orientation.signs 26 0xa195a971a195a971a195a9714031a097a1954391a971a4714351905191747093759174915491a3978194719491747491a9719051))).map Grid.toRows)
private def box18909_0_gram156_run0 : Option (Grid 12) := box18909_0_gram156_run0Rows.map Grid.ofRows
private theorem box18909_0_gram156_run0_eq : (box18909_0_gram150_right.bind (run row18909Orientation.signs 26 0xa195a971a195a971a195a9714031a097a1954391a971a4714351905191747093759174915491a3978194719491747491a9719051)) = box18909_0_gram156_run0 := by decide +kernel

private theorem box18909_0_gram156_run : box18909_0_gram150_right.bind (run row18909Orientation.signs 26 0xa195a971a195a971a195a9714031a097a1954391a971a4714351905191747093759174915491a3978194719491747491a9719051) = box18909_0_gram156_run0 :=
  box18909_0_gram156_run0_eq

private def box18909_0_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram156_run0 0 0 3 9 (-85065168438236) false).map Grid.toRows)
private def box18909_0_gram156_left : Option (Grid 12) := box18909_0_gram156_leftRows.map Grid.ofRows
private theorem box18909_0_gram156_left_eq : splitChild? row18909Orientation.signs box18909_0_gram156_run0 0 0 3 9 (-85065168438236) false = box18909_0_gram156_left := by decide +kernel

private def box18909_0_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram156_run0 0 0 3 9 (-85065168438236) true).map Grid.toRows)
private def box18909_0_gram156_right : Option (Grid 12) := box18909_0_gram156_rightRows.map Grid.ofRows
private theorem box18909_0_gram156_right_eq : splitChild? row18909Orientation.signs box18909_0_gram156_run0 0 0 3 9 (-85065168438236) true = box18909_0_gram156_right := by decide +kernel

private def box18909_0_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram156_left.bind (run row18909Orientation.signs 26 0x321032a521949273925372a1a2714271729021707230a3975397429672a5a1957593a2937093925375a1a971905195319031a321))).map Grid.toRows)
private def box18909_0_gram157_run0 : Option (Grid 12) := box18909_0_gram157_run0Rows.map Grid.ofRows
private theorem box18909_0_gram157_run0_eq : (box18909_0_gram156_left.bind (run row18909Orientation.signs 26 0x321032a521949273925372a1a2714271729021707230a3975397429672a5a1957593a2937093925375a1a971905195319031a321)) = box18909_0_gram157_run0 := by decide +kernel

private theorem box18909_0_gram157_run : box18909_0_gram156_left.bind (run row18909Orientation.signs 26 0x321032a521949273925372a1a2714271729021707230a3975397429672a5a1957593a2937093925375a1a971905195319031a321) = box18909_0_gram157_run0 :=
  box18909_0_gram157_run0_eq

def box18909_0_gram157 : Tree 12 := .close 26 0x321032a521949273925372a1a2714271729021707230a3975397429672a5a1957593a2937093925375a1a971905195319031a321
private theorem box18909_0_gram157_checked : box18909_0_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram156_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram157_run (by decide +kernel)

private def box18909_0_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram156_right.bind (run row18909Orientation.signs 32 0xb3a85397a1957293b193a97392532153a05275a1a491a271a071a480a8402130a3103210539772a5a19575937293a97392532153a05275a12130a3103210a195a973a491a271a071a4802130a3103210539772a5a195b7a3759372937093b183a973907392532153a05275a170a1a271a0712130a3103210b3a8539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a071a840a310539772a5a195a973a352a05275a1a491a271a07172a5a195a973a352a27172a5a195a2937293a352a9717290a1957593a2938193a0937093925375a1a9719031))).map Grid.toRows)
private def box18909_0_gram158_run0 : Option (Grid 12) := box18909_0_gram158_run0Rows.map Grid.ofRows
private theorem box18909_0_gram158_run0_eq : (box18909_0_gram156_right.bind (run row18909Orientation.signs 32 0xb3a85397a1957293b193a97392532153a05275a1a491a271a071a480a8402130a3103210539772a5a19575937293a97392532153a05275a12130a3103210a195a973a491a271a071a4802130a3103210539772a5a195b7a3759372937093b183a973907392532153a05275a170a1a271a0712130a3103210b3a8539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a071a840a310539772a5a195a973a352a05275a1a491a271a07172a5a195a973a352a27172a5a195a2937293a352a9717290a1957593a2938193a0937093925375a1a9719031)) = box18909_0_gram158_run0 := by decide +kernel

private def box18909_0_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram158_run0.bind (run row18909Orientation.signs 32 0xb3a85397a1957293b193a97392532153a05275a1a491a271a071a480a8402130a3103210539772a5a19575937293a97392532153a05275a12130a3103210a195a973a491a271a071a4802130a3103210539772a5a195b7a3759372937093b183a973907392532153a05275a170a1a271a0712130a3103210b3a8539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a071a840a310))).map Grid.toRows)
private def box18909_0_gram158_run32 : Option (Grid 12) := box18909_0_gram158_run32Rows.map Grid.ofRows
private theorem box18909_0_gram158_run32_eq : (box18909_0_gram158_run0.bind (run row18909Orientation.signs 32 0xb3a85397a1957293b193a97392532153a05275a1a491a271a071a480a8402130a3103210539772a5a19575937293a97392532153a05275a12130a3103210a195a973a491a271a071a4802130a3103210539772a5a195b7a3759372937093b183a973907392532153a05275a170a1a271a0712130a3103210b3a8539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a071a840a310)) = box18909_0_gram158_run32 := by decide +kernel

private def box18909_0_gram158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram158_run32.bind (run row18909Orientation.signs 32 0xb3a85397a1957293b193a97392532153a05275a1a491a271a071a480a8402130a3103210539772a5a19575937293a97392532153a05275a12130a3103210a195a973a491a271a071a4802130a3103210539772a5a195b7a3759372937093b183a973907392532153a05275a170a1a271a0712130a3103210b3a8539772a5a195))).map Grid.toRows)
private def box18909_0_gram158_run64 : Option (Grid 12) := box18909_0_gram158_run64Rows.map Grid.ofRows
private theorem box18909_0_gram158_run64_eq : (box18909_0_gram158_run32.bind (run row18909Orientation.signs 32 0xb3a85397a1957293b193a97392532153a05275a1a491a271a071a480a8402130a3103210539772a5a19575937293a97392532153a05275a12130a3103210a195a973a491a271a071a4802130a3103210539772a5a195b7a3759372937093b183a973907392532153a05275a170a1a271a0712130a3103210b3a8539772a5a195)) = box18909_0_gram158_run64 := by decide +kernel

private def box18909_0_gram158_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram158_run64.bind (run row18909Orientation.signs 32 0xb3a85397a1957293b193a97392532153a05275a1a491a271a071a480a8402130a3103210539772a5a19575937293a97392532153a05275a12130a3103210a195))).map Grid.toRows)
private def box18909_0_gram158_run96 : Option (Grid 12) := box18909_0_gram158_run96Rows.map Grid.ofRows
private theorem box18909_0_gram158_run96_eq : (box18909_0_gram158_run64.bind (run row18909Orientation.signs 32 0xb3a85397a1957293b193a97392532153a05275a1a491a271a071a480a8402130a3103210539772a5a19575937293a97392532153a05275a12130a3103210a195)) = box18909_0_gram158_run96 := by decide +kernel

private theorem box18909_0_gram158_run : box18909_0_gram156_right.bind (run row18909Orientation.signs 128 0xb3a85397a1957293b193a97392532153a05275a1a491a271a071a480a8402130a3103210539772a5a19575937293a97392532153a05275a12130a3103210a195a973a491a271a071a4802130a3103210539772a5a195b7a3759372937093b183a973907392532153a05275a170a1a271a0712130a3103210b3a8539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a071a840a310539772a5a195a973a352a05275a1a491a271a07172a5a195a973a352a27172a5a195a2937293a352a9717290a1957593a2938193a0937093925375a1a9719031) = box18909_0_gram158_run96 :=
  run_from_eq row18909Orientation.signs 32 96 0xb3a85397a1957293b193a97392532153a05275a1a491a271a071a480a8402130a3103210539772a5a19575937293a97392532153a05275a12130a3103210a195a973a491a271a071a4802130a3103210539772a5a195b7a3759372937093b183a973907392532153a05275a170a1a271a0712130a3103210b3a8539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a071a840a310539772a5a195a973a352a05275a1a491a271a07172a5a195a973a352a27172a5a195a2937293a352a9717290a1957593a2938193a0937093925375a1a9719031 box18909_0_gram158_run0_eq (run_from_eq row18909Orientation.signs 32 64 0xb3a85397a1957293b193a97392532153a05275a1a491a271a071a480a8402130a3103210539772a5a19575937293a97392532153a05275a12130a3103210a195a973a491a271a071a4802130a3103210539772a5a195b7a3759372937093b183a973907392532153a05275a170a1a271a0712130a3103210b3a8539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a071a840a310 box18909_0_gram158_run32_eq (run_from_eq row18909Orientation.signs 32 32 0xb3a85397a1957293b193a97392532153a05275a1a491a271a071a480a8402130a3103210539772a5a19575937293a97392532153a05275a12130a3103210a195a973a491a271a071a4802130a3103210539772a5a195b7a3759372937093b183a973907392532153a05275a170a1a271a0712130a3103210b3a8539772a5a195 box18909_0_gram158_run64_eq (box18909_0_gram158_run96_eq)))

private def box18909_0_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram158_run96 0 0 5 9 (144501456535328) false).map Grid.toRows)
private def box18909_0_gram158_left : Option (Grid 12) := box18909_0_gram158_leftRows.map Grid.ofRows
private theorem box18909_0_gram158_left_eq : splitChild? row18909Orientation.signs box18909_0_gram158_run96 0 0 5 9 (144501456535328) false = box18909_0_gram158_left := by decide +kernel

private def box18909_0_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram158_run96 0 0 5 9 (144501456535328) true).map Grid.toRows)
private def box18909_0_gram158_right : Option (Grid 12) := box18909_0_gram158_rightRows.map Grid.ofRows
private theorem box18909_0_gram158_right_eq : splitChild? row18909Orientation.signs box18909_0_gram158_run96 0 0 5 9 (144501456535328) true = box18909_0_gram158_right := by decide +kernel

private def box18909_0_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram158_left.bind (run row18909Orientation.signs 32 0xb084b472b0626052b7a140a1b27160516194b18464534253b4726152a0526532b7a1b271a2714271a0714351503163905397429672a56395a195b184b7a3b4a3759354919051))).map Grid.toRows)
private def box18909_0_gram159_run0 : Option (Grid 12) := box18909_0_gram159_run0Rows.map Grid.ofRows
private theorem box18909_0_gram159_run0_eq : (box18909_0_gram158_left.bind (run row18909Orientation.signs 32 0xb084b472b0626052b7a140a1b27160516194b18464534253b4726152a0526532b7a1b271a2714271a0714351503163905397429672a56395a195b184b7a3b4a3759354919051)) = box18909_0_gram159_run0 := by decide +kernel

private def box18909_0_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram159_run0.bind (run row18909Orientation.signs 3 0xb084b472b062))).map Grid.toRows)
private def box18909_0_gram159_run32 : Option (Grid 12) := box18909_0_gram159_run32Rows.map Grid.ofRows
private theorem box18909_0_gram159_run32_eq : (box18909_0_gram159_run0.bind (run row18909Orientation.signs 3 0xb084b472b062)) = box18909_0_gram159_run32 := by decide +kernel

private theorem box18909_0_gram159_run : box18909_0_gram158_left.bind (run row18909Orientation.signs 35 0xb084b472b0626052b7a140a1b27160516194b18464534253b4726152a0526532b7a1b271a2714271a0714351503163905397429672a56395a195b184b7a3b4a3759354919051) = box18909_0_gram159_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0xb084b472b0626052b7a140a1b27160516194b18464534253b4726152a0526532b7a1b271a2714271a0714351503163905397429672a56395a195b184b7a3b4a3759354919051 box18909_0_gram159_run0_eq (box18909_0_gram159_run32_eq)

def box18909_0_gram159 : Tree 12 := .close 35 0xb084b472b0626052b7a140a1b27160516194b18464534253b4726152a0526532b7a1b271a2714271a0714351503163905397429672a56395a195b184b7a3b4a3759354919051
private theorem box18909_0_gram159_checked : box18909_0_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram158_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram159_run (by decide +kernel)

private def box18909_0_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram158_right.bind (run row18909Orientation.signs 32 0xa0b8b096b084b0739073b472a0526052b9326532b7a170a140a1a491b271a27142719051a03150316390a4803210b3a8a3975397429672a56395a195b184b7a3b4a375937293b193a973907392532153a0526052b93275a170a1a491b271a271a9515021a8402130a3103210))).map Grid.toRows)
private def box18909_0_gram160_run0 : Option (Grid 12) := box18909_0_gram160_run0Rows.map Grid.ofRows
private theorem box18909_0_gram160_run0_eq : (box18909_0_gram158_right.bind (run row18909Orientation.signs 32 0xa0b8b096b084b0739073b472a0526052b9326532b7a170a140a1a491b271a27142719051a03150316390a4803210b3a8a3975397429672a56395a195b184b7a3b4a375937293b193a973907392532153a0526052b93275a170a1a491b271a271a9515021a8402130a3103210)) = box18909_0_gram160_run0 := by decide +kernel

private def box18909_0_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram160_run0.bind (run row18909Orientation.signs 22 0xa0b8b096b084b0739073b472a0526052b9326532b7a170a140a1a491b271a27142719051a03150316390a480))).map Grid.toRows)
private def box18909_0_gram160_run32 : Option (Grid 12) := box18909_0_gram160_run32Rows.map Grid.ofRows
private theorem box18909_0_gram160_run32_eq : (box18909_0_gram160_run0.bind (run row18909Orientation.signs 22 0xa0b8b096b084b0739073b472a0526052b9326532b7a170a140a1a491b271a27142719051a03150316390a480)) = box18909_0_gram160_run32 := by decide +kernel

private theorem box18909_0_gram160_run : box18909_0_gram158_right.bind (run row18909Orientation.signs 54 0xa0b8b096b084b0739073b472a0526052b9326532b7a170a140a1a491b271a27142719051a03150316390a4803210b3a8a3975397429672a56395a195b184b7a3b4a375937293b193a973907392532153a0526052b93275a170a1a491b271a271a9515021a8402130a3103210) = box18909_0_gram160_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0xa0b8b096b084b0739073b472a0526052b9326532b7a170a140a1a491b271a27142719051a03150316390a4803210b3a8a3975397429672a56395a195b184b7a3b4a375937293b193a973907392532153a0526052b93275a170a1a491b271a271a9515021a8402130a3103210 box18909_0_gram160_run0_eq (box18909_0_gram160_run32_eq)

def box18909_0_gram160 : Tree 12 := .close 54 0xa0b8b096b084b0739073b472a0526052b9326532b7a170a140a1a491b271a27142719051a03150316390a4803210b3a8a3975397429672a56395a195b184b7a3b4a375937293b193a973907392532153a0526052b93275a170a1a491b271a271a9515021a8402130a3103210
private theorem box18909_0_gram160_checked : box18909_0_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram158_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram160_run (by decide +kernel)

def box18909_0_gram158 : Tree 12 := .split 128 0xb3a85397a1957293b193a97392532153a05275a1a491a271a071a480a8402130a3103210539772a5a19575937293a97392532153a05275a12130a3103210a195a973a491a271a071a4802130a3103210539772a5a195b7a3759372937093b183a973907392532153a05275a170a1a271a0712130a3103210b3a8539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a071a840a310539772a5a195a973a352a05275a1a491a271a07172a5a195a973a352a27172a5a195a2937293a352a9717290a1957593a2938193a0937093925375a1a9719031 5 9 (144501456535328) box18909_0_gram159 box18909_0_gram160
private theorem box18909_0_gram158_checked : box18909_0_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram156_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram158_run box18909_0_gram158_left_eq box18909_0_gram158_right_eq box18909_0_gram159_checked box18909_0_gram160_checked

def box18909_0_gram156 : Tree 12 := .split 26 0xa195a971a195a971a195a9714031a097a1954391a971a4714351905191747093759174915491a3978194719491747491a9719051 3 9 (-85065168438236) box18909_0_gram157 box18909_0_gram158
private theorem box18909_0_gram156_checked : box18909_0_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram150_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram156_run box18909_0_gram156_left_eq box18909_0_gram156_right_eq box18909_0_gram157_checked box18909_0_gram158_checked

def box18909_0_gram150 : Tree 12 := .split 3 0xa19570939051 1 9 (108831982392899) box18909_0_gram151 box18909_0_gram156
private theorem box18909_0_gram150_checked : box18909_0_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram149_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram150_run box18909_0_gram150_left_eq box18909_0_gram150_right_eq box18909_0_gram151_checked box18909_0_gram156_checked

private def box18909_0_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram149_right.bind (run row18909Orientation.signs 14 0xa195a951a195a951a195a951a195a951a195a951a195a951a195a951))).map Grid.toRows)
private def box18909_0_gram161_run0 : Option (Grid 12) := box18909_0_gram161_run0Rows.map Grid.ofRows
private theorem box18909_0_gram161_run0_eq : (box18909_0_gram149_right.bind (run row18909Orientation.signs 14 0xa195a951a195a951a195a951a195a951a195a951a195a951a195a951)) = box18909_0_gram161_run0 := by decide +kernel

private theorem box18909_0_gram161_run : box18909_0_gram149_right.bind (run row18909Orientation.signs 14 0xa195a951a195a951a195a951a195a951a195a951a195a951a195a951) = box18909_0_gram161_run0 :=
  box18909_0_gram161_run0_eq

private def box18909_0_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram161_run0 0 0 1 9 (108831982392899) false).map Grid.toRows)
private def box18909_0_gram161_left : Option (Grid 12) := box18909_0_gram161_leftRows.map Grid.ofRows
private theorem box18909_0_gram161_left_eq : splitChild? row18909Orientation.signs box18909_0_gram161_run0 0 0 1 9 (108831982392899) false = box18909_0_gram161_left := by decide +kernel

private def box18909_0_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram161_run0 0 0 1 9 (108831982392899) true).map Grid.toRows)
private def box18909_0_gram161_right : Option (Grid 12) := box18909_0_gram161_rightRows.map Grid.ofRows
private theorem box18909_0_gram161_right_eq : splitChild? row18909Orientation.signs box18909_0_gram161_run0 0 0 1 9 (108831982392899) true = box18909_0_gram161_right := by decide +kernel

private def box18909_0_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram161_left.bind (run row18909Orientation.signs 14 0x52a3a253a352a291a971a951925121303210a397a1952195a971a951))).map Grid.toRows)
private def box18909_0_gram162_run0 : Option (Grid 12) := box18909_0_gram162_run0Rows.map Grid.ofRows
private theorem box18909_0_gram162_run0_eq : (box18909_0_gram161_left.bind (run row18909Orientation.signs 14 0x52a3a253a352a291a971a951925121303210a397a1952195a971a951)) = box18909_0_gram162_run0 := by decide +kernel

private theorem box18909_0_gram162_run : box18909_0_gram161_left.bind (run row18909Orientation.signs 14 0x52a3a253a352a291a971a951925121303210a397a1952195a971a951) = box18909_0_gram162_run0 :=
  box18909_0_gram162_run0_eq

def box18909_0_gram162 : Tree 12 := .close 14 0x52a3a253a352a291a971a951925121303210a397a1952195a971a951
private theorem box18909_0_gram162_checked : box18909_0_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram161_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram162_run (by decide +kernel)

private def box18909_0_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram161_right.bind (run row18909Orientation.signs 20 0x312032a52194a293a973a352a3974296a2939253a971a9514251a397a1957194917474915491a951))).map Grid.toRows)
private def box18909_0_gram163_run0 : Option (Grid 12) := box18909_0_gram163_run0Rows.map Grid.ofRows
private theorem box18909_0_gram163_run0_eq : (box18909_0_gram161_right.bind (run row18909Orientation.signs 20 0x312032a52194a293a973a352a3974296a2939253a971a9514251a397a1957194917474915491a951)) = box18909_0_gram163_run0 := by decide +kernel

private theorem box18909_0_gram163_run : box18909_0_gram161_right.bind (run row18909Orientation.signs 20 0x312032a52194a293a973a352a3974296a2939253a971a9514251a397a1957194917474915491a951) = box18909_0_gram163_run0 :=
  box18909_0_gram163_run0_eq

def box18909_0_gram163 : Tree 12 := .close 20 0x312032a52194a293a973a352a3974296a2939253a971a9514251a397a1957194917474915491a951
private theorem box18909_0_gram163_checked : box18909_0_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram161_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram163_run (by decide +kernel)

def box18909_0_gram161 : Tree 12 := .split 14 0xa195a951a195a951a195a951a195a951a195a951a195a951a195a951 1 9 (108831982392899) box18909_0_gram162 box18909_0_gram163
private theorem box18909_0_gram161_checked : box18909_0_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram149_right = true :=
  Tree.checkToFrom_split_eq box18909_0_gram161_run box18909_0_gram161_left_eq box18909_0_gram161_right_eq box18909_0_gram162_checked box18909_0_gram163_checked

def box18909_0_gram149 : Tree 12 := .split 3 0x659392539532 5 9 (163529701016808) box18909_0_gram150 box18909_0_gram161
theorem box18909_0_gram149_checked : box18909_0_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram148_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram149_run box18909_0_gram149_left_eq box18909_0_gram149_right_eq box18909_0_gram150_checked box18909_0_gram161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
