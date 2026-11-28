module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram767_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_13_gram777_run0 : Option (Grid 12) := box27686_13_gram777_run0Rows.map Grid.ofRows
private theorem box27686_13_gram777_run0_eq : (box27686_13_gram767_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_13_gram777_run0 := by decide +kernel

private theorem box27686_13_gram777_run : box27686_13_gram767_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_13_gram777_run0 :=
  box27686_13_gram777_run0_eq

private def box27686_13_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram777_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram777_left : Option (Grid 12) := box27686_13_gram777_leftRows.map Grid.ofRows
private theorem box27686_13_gram777_left_eq : splitChild? row27686Orientation.signs box27686_13_gram777_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram777_left := by decide +kernel

private def box27686_13_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram777_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram777_right : Option (Grid 12) := box27686_13_gram777_rightRows.map Grid.ofRows
private theorem box27686_13_gram777_right_eq : splitChild? row27686Orientation.signs box27686_13_gram777_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram777_right := by decide +kernel

private def box27686_13_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram777_left.bind (run row27686Orientation.signs 32 0x90b8b072b781b2818271874184909840b297b19781939783b183918382738173807387a1b7814081847197418741903192a08490a9809840b3989174b193b7839783b18391838173807387a1a081408184718731a9748193a2719840b398917497838173217380739843914387a184a14081437184a084903270983084a743a7a2738173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_13_gram778_run0 : Option (Grid 12) := box27686_13_gram778_run0Rows.map Grid.ofRows
private theorem box27686_13_gram778_run0_eq : (box27686_13_gram777_left.bind (run row27686Orientation.signs 32 0x90b8b072b781b2818271874184909840b297b19781939783b183918382738173807387a1b7814081847197418741903192a08490a9809840b3989174b193b7839783b18391838173807387a1a081408184718731a9748193a2719840b398917497838173217380739843914387a184a14081437184a084903270983084a743a7a2738173a073807387a1a471a3717031)) = box27686_13_gram778_run0 := by decide +kernel

private def box27686_13_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram778_run0.bind (run row27686Orientation.signs 32 0x90b8b072b781b2818271874184909840b297b19781939783b183918382738173807387a1b7814081847197418741903192a08490a9809840b3989174b193b7839783b18391838173807387a1a0814081))).map Grid.toRows)
private def box27686_13_gram778_run32 : Option (Grid 12) := box27686_13_gram778_run32Rows.map Grid.ofRows
private theorem box27686_13_gram778_run32_eq : (box27686_13_gram778_run0.bind (run row27686Orientation.signs 32 0x90b8b072b781b2818271874184909840b297b19781939783b183918382738173807387a1b7814081847197418741903192a08490a9809840b3989174b193b7839783b18391838173807387a1a0814081)) = box27686_13_gram778_run32 := by decide +kernel

private def box27686_13_gram778_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram778_run32.bind (run row27686Orientation.signs 8 0x90b8b072b781b2818271874184909840))).map Grid.toRows)
private def box27686_13_gram778_run64 : Option (Grid 12) := box27686_13_gram778_run64Rows.map Grid.ofRows
private theorem box27686_13_gram778_run64_eq : (box27686_13_gram778_run32.bind (run row27686Orientation.signs 8 0x90b8b072b781b2818271874184909840)) = box27686_13_gram778_run64 := by decide +kernel

private theorem box27686_13_gram778_run : box27686_13_gram777_left.bind (run row27686Orientation.signs 72 0x90b8b072b781b2818271874184909840b297b19781939783b183918382738173807387a1b7814081847197418741903192a08490a9809840b3989174b193b7839783b18391838173807387a1a081408184718731a9748193a2719840b398917497838173217380739843914387a184a14081437184a084903270983084a743a7a2738173a073807387a1a471a3717031) = box27686_13_gram778_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x90b8b072b781b2818271874184909840b297b19781939783b183918382738173807387a1b7814081847197418741903192a08490a9809840b3989174b193b7839783b18391838173807387a1a081408184718731a9748193a2719840b398917497838173217380739843914387a184a14081437184a084903270983084a743a7a2738173a073807387a1a471a3717031 box27686_13_gram778_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x90b8b072b781b2818271874184909840b297b19781939783b183918382738173807387a1b7814081847197418741903192a08490a9809840b3989174b193b7839783b18391838173807387a1a0814081 box27686_13_gram778_run32_eq (box27686_13_gram778_run64_eq))

def box27686_13_gram778 : Tree 12 := .close 72 0x90b8b072b781b2818271874184909840b297b19781939783b183918382738173807387a1b7814081847197418741903192a08490a9809840b3989174b193b7839783b18391838173807387a1a081408184718731a9748193a2719840b398917497838173217380739843914387a184a14081437184a084903270983084a743a7a2738173a073807387a1a471a3717031
private theorem box27686_13_gram778_checked : box27686_13_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram777_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram778_run (by decide +kernel)

private def box27686_13_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram777_right.bind (run row27686Orientation.signs 4 0x3270914343717031))).map Grid.toRows)
private def box27686_13_gram779_run0 : Option (Grid 12) := box27686_13_gram779_run0Rows.map Grid.ofRows
private theorem box27686_13_gram779_run0_eq : (box27686_13_gram777_right.bind (run row27686Orientation.signs 4 0x3270914343717031)) = box27686_13_gram779_run0 := by decide +kernel

private theorem box27686_13_gram779_run : box27686_13_gram777_right.bind (run row27686Orientation.signs 4 0x3270914343717031) = box27686_13_gram779_run0 :=
  box27686_13_gram779_run0_eq

private def box27686_13_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram779_run0 0 0 1 10 (78657869258930) false).map Grid.toRows)
private def box27686_13_gram779_left : Option (Grid 12) := box27686_13_gram779_leftRows.map Grid.ofRows
private theorem box27686_13_gram779_left_eq : splitChild? row27686Orientation.signs box27686_13_gram779_run0 0 0 1 10 (78657869258930) false = box27686_13_gram779_left := by decide +kernel

private def box27686_13_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram779_run0 0 0 1 10 (78657869258930) true).map Grid.toRows)
private def box27686_13_gram779_right : Option (Grid 12) := box27686_13_gram779_rightRows.map Grid.ofRows
private theorem box27686_13_gram779_right_eq : splitChild? row27686Orientation.signs box27686_13_gram779_run0 0 0 1 10 (78657869258930) true = box27686_13_gram779_right := by decide +kernel

private def box27686_13_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram779_left.bind (run row27686Orientation.signs 16 0x765364519830632084a7607287a15471537181738073765387a175a1a4716320))).map Grid.toRows)
private def box27686_13_gram780_run0 : Option (Grid 12) := box27686_13_gram780_run0Rows.map Grid.ofRows
private theorem box27686_13_gram780_run0_eq : (box27686_13_gram779_left.bind (run row27686Orientation.signs 16 0x765364519830632084a7607287a15471537181738073765387a175a1a4716320)) = box27686_13_gram780_run0 := by decide +kernel

private theorem box27686_13_gram780_run : box27686_13_gram779_left.bind (run row27686Orientation.signs 16 0x765364519830632084a7607287a15471537181738073765387a175a1a4716320) = box27686_13_gram780_run0 :=
  box27686_13_gram780_run0_eq

private def box27686_13_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram780_run0 0 0 3 7 (104545043323263) false).map Grid.toRows)
private def box27686_13_gram780_left : Option (Grid 12) := box27686_13_gram780_leftRows.map Grid.ofRows
private theorem box27686_13_gram780_left_eq : splitChild? row27686Orientation.signs box27686_13_gram780_run0 0 0 3 7 (104545043323263) false = box27686_13_gram780_left := by decide +kernel

private def box27686_13_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram780_run0 0 0 3 7 (104545043323263) true).map Grid.toRows)
private def box27686_13_gram780_right : Option (Grid 12) := box27686_13_gram780_rightRows.map Grid.ofRows
private theorem box27686_13_gram780_right_eq : splitChild? row27686Orientation.signs box27686_13_gram780_run0 0 0 3 7 (104545043323263) true = box27686_13_gram780_right := by decide +kernel

private def box27686_13_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram780_left.bind (run row27686Orientation.signs 32 0x849096b861a5a653765363529831637086409783918352738173217376536472607284a14051503184903270983063208073507376536072a371537170313270))).map Grid.toRows)
private def box27686_13_gram781_run0 : Option (Grid 12) := box27686_13_gram781_run0Rows.map Grid.ofRows
private theorem box27686_13_gram781_run0_eq : (box27686_13_gram780_left.bind (run row27686Orientation.signs 32 0x849096b861a5a653765363529831637086409783918352738173217376536472607284a14051503184903270983063208073507376536072a371537170313270)) = box27686_13_gram781_run0 := by decide +kernel

private theorem box27686_13_gram781_run : box27686_13_gram780_left.bind (run row27686Orientation.signs 32 0x849096b861a5a653765363529831637086409783918352738173217376536472607284a14051503184903270983063208073507376536072a371537170313270) = box27686_13_gram781_run0 :=
  box27686_13_gram781_run0_eq

private def box27686_13_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram781_run0 0 0 1 7 (-26410388029249) false).map Grid.toRows)
private def box27686_13_gram781_left : Option (Grid 12) := box27686_13_gram781_leftRows.map Grid.ofRows
private theorem box27686_13_gram781_left_eq : splitChild? row27686Orientation.signs box27686_13_gram781_run0 0 0 1 7 (-26410388029249) false = box27686_13_gram781_left := by decide +kernel

private def box27686_13_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram781_run0 0 0 1 7 (-26410388029249) true).map Grid.toRows)
private def box27686_13_gram781_right : Option (Grid 12) := box27686_13_gram781_rightRows.map Grid.ofRows
private theorem box27686_13_gram781_right_eq : splitChild? row27686Orientation.signs box27686_13_gram781_run0 0 0 1 7 (-26410388029249) true = box27686_13_gram781_right := by decide +kernel

private def box27686_13_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram781_left.bind (run row27686Orientation.signs 32 0x98b696758675978397539843763287a1857184716371537143719541854184a063703270762043a761756084917491838173a073807364536472607287a175a184a142a1a4715471a37163714371a2717031))).map Grid.toRows)
private def box27686_13_gram782_run0 : Option (Grid 12) := box27686_13_gram782_run0Rows.map Grid.ofRows
private theorem box27686_13_gram782_run0_eq : (box27686_13_gram781_left.bind (run row27686Orientation.signs 32 0x98b696758675978397539843763287a1857184716371537143719541854184a063703270762043a761756084917491838173a073807364536472607287a175a184a142a1a4715471a37163714371a2717031)) = box27686_13_gram782_run0 := by decide +kernel

private def box27686_13_gram782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram782_run0.bind (run row27686Orientation.signs 9 0x98b696758675978397539843763287a18571))).map Grid.toRows)
private def box27686_13_gram782_run32 : Option (Grid 12) := box27686_13_gram782_run32Rows.map Grid.ofRows
private theorem box27686_13_gram782_run32_eq : (box27686_13_gram782_run0.bind (run row27686Orientation.signs 9 0x98b696758675978397539843763287a18571)) = box27686_13_gram782_run32 := by decide +kernel

private theorem box27686_13_gram782_run : box27686_13_gram781_left.bind (run row27686Orientation.signs 41 0x98b696758675978397539843763287a1857184716371537143719541854184a063703270762043a761756084917491838173a073807364536472607287a175a184a142a1a4715471a37163714371a2717031) = box27686_13_gram782_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b696758675978397539843763287a1857184716371537143719541854184a063703270762043a761756084917491838173a073807364536472607287a175a184a142a1a4715471a37163714371a2717031 box27686_13_gram782_run0_eq (box27686_13_gram782_run32_eq)

def box27686_13_gram782 : Tree 12 := .close 41 0x98b696758675978397539843763287a1857184716371537143719541854184a063703270762043a761756084917491838173a073807364536472607287a175a184a142a1a4715471a37163714371a2717031
private theorem box27686_13_gram782_checked : box27686_13_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram781_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram782_run (by decide +kernel)

private def box27686_13_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram781_right.bind (run row27686Orientation.signs 16 0x98b69675978386719541762196b8867561758173217387a175a1867185717621))).map Grid.toRows)
private def box27686_13_gram783_run0 : Option (Grid 12) := box27686_13_gram783_run0Rows.map Grid.ofRows
private theorem box27686_13_gram783_run0_eq : (box27686_13_gram781_right.bind (run row27686Orientation.signs 16 0x98b69675978386719541762196b8867561758173217387a175a1867185717621)) = box27686_13_gram783_run0 := by decide +kernel

private theorem box27686_13_gram783_run : box27686_13_gram781_right.bind (run row27686Orientation.signs 16 0x98b69675978386719541762196b8867561758173217387a175a1867185717621) = box27686_13_gram783_run0 :=
  box27686_13_gram783_run0_eq

def box27686_13_gram783 : Tree 12 := .close 16 0x98b69675978386719541762196b8867561758173217387a175a1867185717621
private theorem box27686_13_gram783_checked : box27686_13_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram781_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram783_run (by decide +kernel)

def box27686_13_gram781 : Tree 12 := .split 32 0x849096b861a5a653765363529831637086409783918352738173217376536472607284a14051503184903270983063208073507376536072a371537170313270 1 7 (-26410388029249) box27686_13_gram782 box27686_13_gram783
private theorem box27686_13_gram781_checked : box27686_13_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram780_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram781_run box27686_13_gram781_left_eq box27686_13_gram781_right_eq box27686_13_gram782_checked box27686_13_gram783_checked

private def box27686_13_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram780_right.bind (run row27686Orientation.signs 32 0x7621768021308720321086b996b832a82187608782b68675617561829672b281a2718271762192a0218086b996b882b661a5a685b281a271a690b180218086b996b882b6864086b996b8b098b297b19780736453b79276929672b7819831903192a06370864096b8b297b197a974978391838273817376536453607287a185a184a1b781a081a271983192a084904390b18063708640b0988173217380737653645364726072b06287a1a081a971a2714051983190315031637032706320b0a8b193a983b783978391838573427381732173a0738073507376536072a3716371537143717031))).map Grid.toRows)
private def box27686_13_gram784_run0 : Option (Grid 12) := box27686_13_gram784_run0Rows.map Grid.ofRows
private theorem box27686_13_gram784_run0_eq : (box27686_13_gram780_right.bind (run row27686Orientation.signs 32 0x7621768021308720321086b996b832a82187608782b68675617561829672b281a2718271762192a0218086b996b882b661a5a685b281a271a690b180218086b996b882b6864086b996b8b098b297b19780736453b79276929672b7819831903192a06370864096b8b297b197a974978391838273817376536453607287a185a184a1b781a081a271983192a084904390b18063708640b0988173217380737653645364726072b06287a1a081a971a2714051983190315031637032706320b0a8b193a983b783978391838573427381732173a0738073507376536072a3716371537143717031)) = box27686_13_gram784_run0 := by decide +kernel

private def box27686_13_gram784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram784_run0.bind (run row27686Orientation.signs 32 0x7621768021308720321086b996b832a82187608782b68675617561829672b281a2718271762192a0218086b996b882b661a5a685b281a271a690b180218086b996b882b6864086b996b8b098b297b19780736453b79276929672b7819831903192a06370864096b8b297b197a974978391838273817376536453607287a185a184a1b781a081a271983192a084904390b18063708640b0988173217380737653645364726072))).map Grid.toRows)
private def box27686_13_gram784_run32 : Option (Grid 12) := box27686_13_gram784_run32Rows.map Grid.ofRows
private theorem box27686_13_gram784_run32_eq : (box27686_13_gram784_run0.bind (run row27686Orientation.signs 32 0x7621768021308720321086b996b832a82187608782b68675617561829672b281a2718271762192a0218086b996b882b661a5a685b281a271a690b180218086b996b882b6864086b996b8b098b297b19780736453b79276929672b7819831903192a06370864096b8b297b197a974978391838273817376536453607287a185a184a1b781a081a271983192a084904390b18063708640b0988173217380737653645364726072)) = box27686_13_gram784_run32 := by decide +kernel

private def box27686_13_gram784_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram784_run32.bind (run row27686Orientation.signs 32 0x7621768021308720321086b996b832a82187608782b68675617561829672b281a2718271762192a0218086b996b882b661a5a685b281a271a690b180218086b996b882b6864086b996b8b098b297b19780736453b79276929672b7819831903192a063708640))).map Grid.toRows)
private def box27686_13_gram784_run64 : Option (Grid 12) := box27686_13_gram784_run64Rows.map Grid.ofRows
private theorem box27686_13_gram784_run64_eq : (box27686_13_gram784_run32.bind (run row27686Orientation.signs 32 0x7621768021308720321086b996b832a82187608782b68675617561829672b281a2718271762192a0218086b996b882b661a5a685b281a271a690b180218086b996b882b6864086b996b8b098b297b19780736453b79276929672b7819831903192a063708640)) = box27686_13_gram784_run64 := by decide +kernel

private def box27686_13_gram784_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram784_run64.bind (run row27686Orientation.signs 19 0x7621768021308720321086b996b832a82187608782b68675617561829672b281a27182717621))).map Grid.toRows)
private def box27686_13_gram784_run96 : Option (Grid 12) := box27686_13_gram784_run96Rows.map Grid.ofRows
private theorem box27686_13_gram784_run96_eq : (box27686_13_gram784_run64.bind (run row27686Orientation.signs 19 0x7621768021308720321086b996b832a82187608782b68675617561829672b281a27182717621)) = box27686_13_gram784_run96 := by decide +kernel

private theorem box27686_13_gram784_run : box27686_13_gram780_right.bind (run row27686Orientation.signs 115 0x7621768021308720321086b996b832a82187608782b68675617561829672b281a2718271762192a0218086b996b882b661a5a685b281a271a690b180218086b996b882b6864086b996b8b098b297b19780736453b79276929672b7819831903192a06370864096b8b297b197a974978391838273817376536453607287a185a184a1b781a081a271983192a084904390b18063708640b0988173217380737653645364726072b06287a1a081a971a2714051983190315031637032706320b0a8b193a983b783978391838573427381732173a0738073507376536072a3716371537143717031) = box27686_13_gram784_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0x7621768021308720321086b996b832a82187608782b68675617561829672b281a2718271762192a0218086b996b882b661a5a685b281a271a690b180218086b996b882b6864086b996b8b098b297b19780736453b79276929672b7819831903192a06370864096b8b297b197a974978391838273817376536453607287a185a184a1b781a081a271983192a084904390b18063708640b0988173217380737653645364726072b06287a1a081a971a2714051983190315031637032706320b0a8b193a983b783978391838573427381732173a0738073507376536072a3716371537143717031 box27686_13_gram784_run0_eq (run_from_eq row27686Orientation.signs 32 51 0x7621768021308720321086b996b832a82187608782b68675617561829672b281a2718271762192a0218086b996b882b661a5a685b281a271a690b180218086b996b882b6864086b996b8b098b297b19780736453b79276929672b7819831903192a06370864096b8b297b197a974978391838273817376536453607287a185a184a1b781a081a271983192a084904390b18063708640b0988173217380737653645364726072 box27686_13_gram784_run32_eq (run_from_eq row27686Orientation.signs 32 19 0x7621768021308720321086b996b832a82187608782b68675617561829672b281a2718271762192a0218086b996b882b661a5a685b281a271a690b180218086b996b882b6864086b996b8b098b297b19780736453b79276929672b7819831903192a063708640 box27686_13_gram784_run64_eq (box27686_13_gram784_run96_eq)))

def box27686_13_gram784 : Tree 12 := .close 115 0x7621768021308720321086b996b832a82187608782b68675617561829672b281a2718271762192a0218086b996b882b661a5a685b281a271a690b180218086b996b882b6864086b996b8b098b297b19780736453b79276929672b7819831903192a06370864096b8b297b197a974978391838273817376536453607287a185a184a1b781a081a271983192a084904390b18063708640b0988173217380737653645364726072b06287a1a081a971a2714051983190315031637032706320b0a8b193a983b783978391838573427381732173a0738073507376536072a3716371537143717031
private theorem box27686_13_gram784_checked : box27686_13_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram780_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram784_run (by decide +kernel)

def box27686_13_gram780 : Tree 12 := .split 16 0x765364519830632084a7607287a15471537181738073765387a175a1a4716320 3 7 (104545043323263) box27686_13_gram781 box27686_13_gram784
private theorem box27686_13_gram780_checked : box27686_13_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram779_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram780_run box27686_13_gram780_left_eq box27686_13_gram780_right_eq box27686_13_gram781_checked box27686_13_gram784_checked

private def box27686_13_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram779_right.bind (run row27686Orientation.signs 4 0x547187a175a1a471))).map Grid.toRows)
private def box27686_13_gram785_run0 : Option (Grid 12) := box27686_13_gram785_run0Rows.map Grid.ofRows
private theorem box27686_13_gram785_run0_eq : (box27686_13_gram779_right.bind (run row27686Orientation.signs 4 0x547187a175a1a471)) = box27686_13_gram785_run0 := by decide +kernel

private theorem box27686_13_gram785_run : box27686_13_gram779_right.bind (run row27686Orientation.signs 4 0x547187a175a1a471) = box27686_13_gram785_run0 :=
  box27686_13_gram785_run0_eq

private def box27686_13_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram785_run0 0 0 3 7 (104545043323263) false).map Grid.toRows)
private def box27686_13_gram785_left : Option (Grid 12) := box27686_13_gram785_leftRows.map Grid.ofRows
private theorem box27686_13_gram785_left_eq : splitChild? row27686Orientation.signs box27686_13_gram785_run0 0 0 3 7 (104545043323263) false = box27686_13_gram785_left := by decide +kernel

private def box27686_13_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram785_run0 0 0 3 7 (104545043323263) true).map Grid.toRows)
private def box27686_13_gram785_right : Option (Grid 12) := box27686_13_gram785_rightRows.map Grid.ofRows
private theorem box27686_13_gram785_right_eq : splitChild? row27686Orientation.signs box27686_13_gram785_run0 0 0 3 7 (104545043323263) true = box27686_13_gram785_right := by decide +kernel

private def box27686_13_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram785_left.bind (run row27686Orientation.signs 14 0x60727653632060727653983063205273817321738073327053717031))).map Grid.toRows)
private def box27686_13_gram786_run0 : Option (Grid 12) := box27686_13_gram786_run0Rows.map Grid.ofRows
private theorem box27686_13_gram786_run0_eq : (box27686_13_gram785_left.bind (run row27686Orientation.signs 14 0x60727653632060727653983063205273817321738073327053717031)) = box27686_13_gram786_run0 := by decide +kernel

private theorem box27686_13_gram786_run : box27686_13_gram785_left.bind (run row27686Orientation.signs 14 0x60727653632060727653983063205273817321738073327053717031) = box27686_13_gram786_run0 :=
  box27686_13_gram786_run0_eq

private def box27686_13_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram786_run0 0 0 1 7 (-26410388029249) false).map Grid.toRows)
private def box27686_13_gram786_left : Option (Grid 12) := box27686_13_gram786_leftRows.map Grid.ofRows
private theorem box27686_13_gram786_left_eq : splitChild? row27686Orientation.signs box27686_13_gram786_run0 0 0 1 7 (-26410388029249) false = box27686_13_gram786_left := by decide +kernel

private def box27686_13_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram786_run0 0 0 1 7 (-26410388029249) true).map Grid.toRows)
private def box27686_13_gram786_right : Option (Grid 12) := box27686_13_gram786_rightRows.map Grid.ofRows
private theorem box27686_13_gram786_right_eq : splitChild? row27686Orientation.signs box27686_13_gram786_run0 0 0 1 7 (-26410388029249) true = box27686_13_gram786_right := by decide +kernel

private def box27686_13_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram786_left.bind (run row27686Orientation.signs 32 0x409898b6967586759753984386718571537143714051954185415031762184a021a0849043a761a59174978391838173a07380735073a653a072635287a175a184a1a4715471a3715371a27170316320))).map Grid.toRows)
private def box27686_13_gram787_run0 : Option (Grid 12) := box27686_13_gram787_run0Rows.map Grid.ofRows
private theorem box27686_13_gram787_run0_eq : (box27686_13_gram786_left.bind (run row27686Orientation.signs 32 0x409898b6967586759753984386718571537143714051954185415031762184a021a0849043a761a59174978391838173a07380735073a653a072635287a175a184a1a4715471a3715371a27170316320)) = box27686_13_gram787_run0 := by decide +kernel

private def box27686_13_gram787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram787_run0.bind (run row27686Orientation.signs 8 0x409898b6967586759753984386718571))).map Grid.toRows)
private def box27686_13_gram787_run32 : Option (Grid 12) := box27686_13_gram787_run32Rows.map Grid.ofRows
private theorem box27686_13_gram787_run32_eq : (box27686_13_gram787_run0.bind (run row27686Orientation.signs 8 0x409898b6967586759753984386718571)) = box27686_13_gram787_run32 := by decide +kernel

private theorem box27686_13_gram787_run : box27686_13_gram786_left.bind (run row27686Orientation.signs 40 0x409898b6967586759753984386718571537143714051954185415031762184a021a0849043a761a59174978391838173a07380735073a653a072635287a175a184a1a4715471a3715371a27170316320) = box27686_13_gram787_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b6967586759753984386718571537143714051954185415031762184a021a0849043a761a59174978391838173a07380735073a653a072635287a175a184a1a4715471a3715371a27170316320 box27686_13_gram787_run0_eq (box27686_13_gram787_run32_eq)

def box27686_13_gram787 : Tree 12 := .close 40 0x409898b6967586759753984386718571537143714051954185415031762184a021a0849043a761a59174978391838173a07380735073a653a072635287a175a184a1a4715471a3715371a27170316320
private theorem box27686_13_gram787_checked : box27686_13_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram786_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram787_run (by decide +kernel)

private def box27686_13_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram786_right.bind (run row27686Orientation.signs 27 0x86b996b898b6967586759783867385739541762121a061a52173a073a6539143a072635287a175a1a371637153714371a27170316320))).map Grid.toRows)
private def box27686_13_gram788_run0 : Option (Grid 12) := box27686_13_gram788_run0Rows.map Grid.ofRows
private theorem box27686_13_gram788_run0_eq : (box27686_13_gram786_right.bind (run row27686Orientation.signs 27 0x86b996b898b6967586759783867385739541762121a061a52173a073a6539143a072635287a175a1a371637153714371a27170316320)) = box27686_13_gram788_run0 := by decide +kernel

private theorem box27686_13_gram788_run : box27686_13_gram786_right.bind (run row27686Orientation.signs 27 0x86b996b898b6967586759783867385739541762121a061a52173a073a6539143a072635287a175a1a371637153714371a27170316320) = box27686_13_gram788_run0 :=
  box27686_13_gram788_run0_eq

def box27686_13_gram788 : Tree 12 := .close 27 0x86b996b898b6967586759783867385739541762121a061a52173a073a6539143a072635287a175a1a371637153714371a27170316320
private theorem box27686_13_gram788_checked : box27686_13_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram786_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram788_run (by decide +kernel)

def box27686_13_gram786 : Tree 12 := .split 14 0x60727653632060727653983063205273817321738073327053717031 1 7 (-26410388029249) box27686_13_gram787 box27686_13_gram788
private theorem box27686_13_gram786_checked : box27686_13_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram785_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram786_run box27686_13_gram786_left_eq box27686_13_gram786_right_eq box27686_13_gram787_checked box27686_13_gram788_checked

private def box27686_13_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram785_right.bind (run row27686Orientation.signs 32 0x7653607263707653607263707653607263707653607263708173765387a184904390632081736472607287a14051427381732173765350a184a08490327098306320a07380735073a0726072a37153717031))).map Grid.toRows)
private def box27686_13_gram789_run0 : Option (Grid 12) := box27686_13_gram789_run0Rows.map Grid.ofRows
private theorem box27686_13_gram789_run0_eq : (box27686_13_gram785_right.bind (run row27686Orientation.signs 32 0x7653607263707653607263707653607263707653607263708173765387a184904390632081736472607287a14051427381732173765350a184a08490327098306320a07380735073a0726072a37153717031)) = box27686_13_gram789_run0 := by decide +kernel

private def box27686_13_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram789_run0.bind (run row27686Orientation.signs 9 0x765360726370765360726370765360726370))).map Grid.toRows)
private def box27686_13_gram789_run32 : Option (Grid 12) := box27686_13_gram789_run32Rows.map Grid.ofRows
private theorem box27686_13_gram789_run32_eq : (box27686_13_gram789_run0.bind (run row27686Orientation.signs 9 0x765360726370765360726370765360726370)) = box27686_13_gram789_run32 := by decide +kernel

private theorem box27686_13_gram789_run : box27686_13_gram785_right.bind (run row27686Orientation.signs 41 0x7653607263707653607263707653607263707653607263708173765387a184904390632081736472607287a14051427381732173765350a184a08490327098306320a07380735073a0726072a37153717031) = box27686_13_gram789_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x7653607263707653607263707653607263707653607263708173765387a184904390632081736472607287a14051427381732173765350a184a08490327098306320a07380735073a0726072a37153717031 box27686_13_gram789_run0_eq (box27686_13_gram789_run32_eq)

private def box27686_13_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram789_run32 0 0 1 7 (-26410388029249) false).map Grid.toRows)
private def box27686_13_gram789_left : Option (Grid 12) := box27686_13_gram789_leftRows.map Grid.ofRows
private theorem box27686_13_gram789_left_eq : splitChild? row27686Orientation.signs box27686_13_gram789_run32 0 0 1 7 (-26410388029249) false = box27686_13_gram789_left := by decide +kernel

private def box27686_13_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram789_run32 0 0 1 7 (-26410388029249) true).map Grid.toRows)
private def box27686_13_gram789_right : Option (Grid 12) := box27686_13_gram789_rightRows.map Grid.ofRows
private theorem box27686_13_gram789_right_eq : splitChild? row27686Orientation.signs box27686_13_gram789_run32 0 0 1 7 (-26410388029249) true = box27686_13_gram789_right := by decide +kernel

private def box27686_13_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram789_left.bind (run row27686Orientation.signs 32 0x861086b960a996b861a5a6858073a653984396726072635287a18571537143718541973184a092a03270a940864043a764a59174a983978352738173a0738073a65376536453a072607287a175a184a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_13_gram790_run0 : Option (Grid 12) := box27686_13_gram790_run0Rows.map Grid.ofRows
private theorem box27686_13_gram790_run0_eq : (box27686_13_gram789_left.bind (run row27686Orientation.signs 32 0x861086b960a996b861a5a6858073a653984396726072635287a18571537143718541973184a092a03270a940864043a764a59174a983978352738173a0738073a65376536453a072607287a175a184a1a4715471a371637153714371a2717031)) = box27686_13_gram790_run0 := by decide +kernel

private def box27686_13_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram790_run0.bind (run row27686Orientation.signs 16 0x861086b960a996b861a5a6858073a653984396726072635287a1857153714371))).map Grid.toRows)
private def box27686_13_gram790_run32 : Option (Grid 12) := box27686_13_gram790_run32Rows.map Grid.ofRows
private theorem box27686_13_gram790_run32_eq : (box27686_13_gram790_run0.bind (run row27686Orientation.signs 16 0x861086b960a996b861a5a6858073a653984396726072635287a1857153714371)) = box27686_13_gram790_run32 := by decide +kernel

private theorem box27686_13_gram790_run : box27686_13_gram789_left.bind (run row27686Orientation.signs 48 0x861086b960a996b861a5a6858073a653984396726072635287a18571537143718541973184a092a03270a940864043a764a59174a983978352738173a0738073a65376536453a072607287a175a184a1a4715471a371637153714371a2717031) = box27686_13_gram790_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x861086b960a996b861a5a6858073a653984396726072635287a18571537143718541973184a092a03270a940864043a764a59174a983978352738173a0738073a65376536453a072607287a175a184a1a4715471a371637153714371a2717031 box27686_13_gram790_run0_eq (box27686_13_gram790_run32_eq)

def box27686_13_gram790 : Tree 12 := .close 48 0x861086b960a996b861a5a6858073a653984396726072635287a18571537143718541973184a092a03270a940864043a764a59174a983978352738173a0738073a65376536453a072607287a175a184a1a4715471a371637153714371a2717031
private theorem box27686_13_gram790_checked : box27686_13_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram789_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram790_run (by decide +kernel)

private def box27686_13_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram789_right.bind (run row27686Orientation.signs 32 0x826585628671762182a086b996b821a761a58573827352732173a6539672a072635287a15371a27192a021a032708640983021a7a974a983978352738173a073807364539043a072607287a175a184a1a4715471a371637153714371a27170316370))).map Grid.toRows)
private def box27686_13_gram791_run0 : Option (Grid 12) := box27686_13_gram791_run0Rows.map Grid.ofRows
private theorem box27686_13_gram791_run0_eq : (box27686_13_gram789_right.bind (run row27686Orientation.signs 32 0x826585628671762182a086b996b821a761a58573827352732173a6539672a072635287a15371a27192a021a032708640983021a7a974a983978352738173a073807364539043a072607287a175a184a1a4715471a371637153714371a27170316370)) = box27686_13_gram791_run0 := by decide +kernel

private def box27686_13_gram791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram791_run0.bind (run row27686Orientation.signs 17 0x826585628671762182a086b996b821a761a58573827352732173a6539672a0726352))).map Grid.toRows)
private def box27686_13_gram791_run32 : Option (Grid 12) := box27686_13_gram791_run32Rows.map Grid.ofRows
private theorem box27686_13_gram791_run32_eq : (box27686_13_gram791_run0.bind (run row27686Orientation.signs 17 0x826585628671762182a086b996b821a761a58573827352732173a6539672a0726352)) = box27686_13_gram791_run32 := by decide +kernel

private theorem box27686_13_gram791_run : box27686_13_gram789_right.bind (run row27686Orientation.signs 49 0x826585628671762182a086b996b821a761a58573827352732173a6539672a072635287a15371a27192a021a032708640983021a7a974a983978352738173a073807364539043a072607287a175a184a1a4715471a371637153714371a27170316370) = box27686_13_gram791_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x826585628671762182a086b996b821a761a58573827352732173a6539672a072635287a15371a27192a021a032708640983021a7a974a983978352738173a073807364539043a072607287a175a184a1a4715471a371637153714371a27170316370 box27686_13_gram791_run0_eq (box27686_13_gram791_run32_eq)

def box27686_13_gram791 : Tree 12 := .close 49 0x826585628671762182a086b996b821a761a58573827352732173a6539672a072635287a15371a27192a021a032708640983021a7a974a983978352738173a073807364539043a072607287a175a184a1a4715471a371637153714371a27170316370
private theorem box27686_13_gram791_checked : box27686_13_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram789_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram791_run (by decide +kernel)

def box27686_13_gram789 : Tree 12 := .split 41 0x7653607263707653607263707653607263707653607263708173765387a184904390632081736472607287a14051427381732173765350a184a08490327098306320a07380735073a0726072a37153717031 1 7 (-26410388029249) box27686_13_gram790 box27686_13_gram791
private theorem box27686_13_gram789_checked : box27686_13_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram785_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram789_run box27686_13_gram789_left_eq box27686_13_gram789_right_eq box27686_13_gram790_checked box27686_13_gram791_checked

def box27686_13_gram785 : Tree 12 := .split 4 0x547187a175a1a471 3 7 (104545043323263) box27686_13_gram786 box27686_13_gram789
private theorem box27686_13_gram785_checked : box27686_13_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram779_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram785_run box27686_13_gram785_left_eq box27686_13_gram785_right_eq box27686_13_gram786_checked box27686_13_gram789_checked

def box27686_13_gram779 : Tree 12 := .split 4 0x3270914343717031 1 10 (78657869258930) box27686_13_gram780 box27686_13_gram785
private theorem box27686_13_gram779_checked : box27686_13_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram777_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram779_run box27686_13_gram779_left_eq box27686_13_gram779_right_eq box27686_13_gram780_checked box27686_13_gram785_checked

def box27686_13_gram777 : Tree 12 := .split 1 0x9230 1 7 (-32215663721436) box27686_13_gram778 box27686_13_gram779
theorem box27686_13_gram777_checked : box27686_13_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram767_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram777_run box27686_13_gram777_left_eq box27686_13_gram777_right_eq box27686_13_gram778_checked box27686_13_gram779_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
