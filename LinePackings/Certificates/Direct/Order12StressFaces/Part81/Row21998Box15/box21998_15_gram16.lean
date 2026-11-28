module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.Bounds

/-! # Gram checks for row 21998 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram4_right.bind (run row21998Orientation.signs 1 0x7152))).map Grid.toRows)
private def box21998_15_gram16_run0 : Option (Grid 12) := box21998_15_gram16_run0Rows.map Grid.ofRows
private theorem box21998_15_gram16_run0_eq : (box21998_15_gram4_right.bind (run row21998Orientation.signs 1 0x7152)) = box21998_15_gram16_run0 := by decide +kernel

private theorem box21998_15_gram16_run : box21998_15_gram4_right.bind (run row21998Orientation.signs 1 0x7152) = box21998_15_gram16_run0 :=
  box21998_15_gram16_run0_eq

private def box21998_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram16_run0 0 0 0 8 (143719492372233) false).map Grid.toRows)
private def box21998_15_gram16_left : Option (Grid 12) := box21998_15_gram16_leftRows.map Grid.ofRows
private theorem box21998_15_gram16_left_eq : splitChild? row21998Orientation.signs box21998_15_gram16_run0 0 0 0 8 (143719492372233) false = box21998_15_gram16_left := by decide +kernel

private def box21998_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram16_run0 0 0 0 8 (143719492372233) true).map Grid.toRows)
private def box21998_15_gram16_right : Option (Grid 12) := box21998_15_gram16_rightRows.map Grid.ofRows
private theorem box21998_15_gram16_right_eq : splitChild? row21998Orientation.signs box21998_15_gram16_run0 0 0 0 8 (143719492372233) true = box21998_15_gram16_right := by decide +kernel

private def box21998_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram16_left.bind (run row21998Orientation.signs 2 0x50212180))).map Grid.toRows)
private def box21998_15_gram17_run0 : Option (Grid 12) := box21998_15_gram17_run0Rows.map Grid.ofRows
private theorem box21998_15_gram17_run0_eq : (box21998_15_gram16_left.bind (run row21998Orientation.signs 2 0x50212180)) = box21998_15_gram17_run0 := by decide +kernel

private theorem box21998_15_gram17_run : box21998_15_gram16_left.bind (run row21998Orientation.signs 2 0x50212180) = box21998_15_gram17_run0 :=
  box21998_15_gram17_run0_eq

def box21998_15_gram17 : Tree 12 := .close 2 0x50212180
private theorem box21998_15_gram17_checked : box21998_15_gram17.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box21998_15_gram17_run (by decide +kernel)

private def box21998_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram16_right.bind (run row21998Orientation.signs 2 0x90839180))).map Grid.toRows)
private def box21998_15_gram18_run0 : Option (Grid 12) := box21998_15_gram18_run0Rows.map Grid.ofRows
private theorem box21998_15_gram18_run0_eq : (box21998_15_gram16_right.bind (run row21998Orientation.signs 2 0x90839180)) = box21998_15_gram18_run0 := by decide +kernel

private theorem box21998_15_gram18_run : box21998_15_gram16_right.bind (run row21998Orientation.signs 2 0x90839180) = box21998_15_gram18_run0 :=
  box21998_15_gram18_run0_eq

private def box21998_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram18_run0 0 0 2 8 (94566645884707) false).map Grid.toRows)
private def box21998_15_gram18_left : Option (Grid 12) := box21998_15_gram18_leftRows.map Grid.ofRows
private theorem box21998_15_gram18_left_eq : splitChild? row21998Orientation.signs box21998_15_gram18_run0 0 0 2 8 (94566645884707) false = box21998_15_gram18_left := by decide +kernel

private def box21998_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram18_run0 0 0 2 8 (94566645884707) true).map Grid.toRows)
private def box21998_15_gram18_right : Option (Grid 12) := box21998_15_gram18_rightRows.map Grid.ofRows
private theorem box21998_15_gram18_right_eq : splitChild? row21998Orientation.signs box21998_15_gram18_run0 0 0 2 8 (94566645884707) true = box21998_15_gram18_right := by decide +kernel

private theorem box21998_15_gram19_run : box21998_15_gram18_left.bind (run row21998Orientation.signs 0 0x0) = box21998_15_gram18_left :=
  run_from_zero row21998Orientation.signs 0 box21998_15_gram18_left

private def box21998_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram18_left 0 0 0 8 (154716053251767) false).map Grid.toRows)
private def box21998_15_gram19_left : Option (Grid 12) := box21998_15_gram19_leftRows.map Grid.ofRows
private theorem box21998_15_gram19_left_eq : splitChild? row21998Orientation.signs box21998_15_gram18_left 0 0 0 8 (154716053251767) false = box21998_15_gram19_left := by decide +kernel

private def box21998_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram18_left 0 0 0 8 (154716053251767) true).map Grid.toRows)
private def box21998_15_gram19_right : Option (Grid 12) := box21998_15_gram19_rightRows.map Grid.ofRows
private theorem box21998_15_gram19_right_eq : splitChild? row21998Orientation.signs box21998_15_gram18_left 0 0 0 8 (154716053251767) true = box21998_15_gram19_right := by decide +kernel

private def box21998_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram19_left.bind (run row21998Orientation.signs 4 0x2083325121808130))).map Grid.toRows)
private def box21998_15_gram20_run0 : Option (Grid 12) := box21998_15_gram20_run0Rows.map Grid.ofRows
private theorem box21998_15_gram20_run0_eq : (box21998_15_gram19_left.bind (run row21998Orientation.signs 4 0x2083325121808130)) = box21998_15_gram20_run0 := by decide +kernel

private theorem box21998_15_gram20_run : box21998_15_gram19_left.bind (run row21998Orientation.signs 4 0x2083325121808130) = box21998_15_gram20_run0 :=
  box21998_15_gram20_run0_eq

def box21998_15_gram20 : Tree 12 := .close 4 0x2083325121808130
private theorem box21998_15_gram20_checked : box21998_15_gram20.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box21998_15_gram20_run (by decide +kernel)

private def box21998_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram19_right.bind (run row21998Orientation.signs 32 0x8074706484726072709140919781849074904280946074ba84a7719476826072b7324091978142318690b4909460321074ba73857185b2532153768273826072b73240918690b490749043907190946032102153768273826072439140919781b05185215321869094603210b198a897738571852153768271826082b83240919781768185215321869061909460913085107185b0939083b25321537182708260823251852153218690218081308520))).map Grid.toRows)
private def box21998_15_gram21_run0 : Option (Grid 12) := box21998_15_gram21_run0Rows.map Grid.ofRows
private theorem box21998_15_gram21_run0_eq : (box21998_15_gram19_right.bind (run row21998Orientation.signs 32 0x8074706484726072709140919781849074904280946074ba84a7719476826072b7324091978142318690b4909460321074ba73857185b2532153768273826072b73240918690b490749043907190946032102153768273826072439140919781b05185215321869094603210b198a897738571852153768271826082b83240919781768185215321869061909460913085107185b0939083b25321537182708260823251852153218690218081308520)) = box21998_15_gram21_run0 := by decide +kernel

private def box21998_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram21_run0.bind (run row21998Orientation.signs 32 0x8074706484726072709140919781849074904280946074ba84a7719476826072b7324091978142318690b4909460321074ba73857185b2532153768273826072b73240918690b490749043907190946032102153768273826072439140919781b05185215321869094603210b198a897))).map Grid.toRows)
private def box21998_15_gram21_run32 : Option (Grid 12) := box21998_15_gram21_run32Rows.map Grid.ofRows
private theorem box21998_15_gram21_run32_eq : (box21998_15_gram21_run0.bind (run row21998Orientation.signs 32 0x8074706484726072709140919781849074904280946074ba84a7719476826072b7324091978142318690b4909460321074ba73857185b2532153768273826072b73240918690b490749043907190946032102153768273826072439140919781b05185215321869094603210b198a897)) = box21998_15_gram21_run32 := by decide +kernel

private def box21998_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram21_run32.bind (run row21998Orientation.signs 24 0x8074706484726072709140919781849074904280946074ba84a7719476826072b7324091978142318690b49094603210))).map Grid.toRows)
private def box21998_15_gram21_run64 : Option (Grid 12) := box21998_15_gram21_run64Rows.map Grid.ofRows
private theorem box21998_15_gram21_run64_eq : (box21998_15_gram21_run32.bind (run row21998Orientation.signs 24 0x8074706484726072709140919781849074904280946074ba84a7719476826072b7324091978142318690b49094603210)) = box21998_15_gram21_run64 := by decide +kernel

private theorem box21998_15_gram21_run : box21998_15_gram19_right.bind (run row21998Orientation.signs 88 0x8074706484726072709140919781849074904280946074ba84a7719476826072b7324091978142318690b4909460321074ba73857185b2532153768273826072b73240918690b490749043907190946032102153768273826072439140919781b05185215321869094603210b198a897738571852153768271826082b83240919781768185215321869061909460913085107185b0939083b25321537182708260823251852153218690218081308520) = box21998_15_gram21_run64 :=
  run_from_eq row21998Orientation.signs 32 56 0x8074706484726072709140919781849074904280946074ba84a7719476826072b7324091978142318690b4909460321074ba73857185b2532153768273826072b73240918690b490749043907190946032102153768273826072439140919781b05185215321869094603210b198a897738571852153768271826082b83240919781768185215321869061909460913085107185b0939083b25321537182708260823251852153218690218081308520 box21998_15_gram21_run0_eq (run_from_eq row21998Orientation.signs 32 24 0x8074706484726072709140919781849074904280946074ba84a7719476826072b7324091978142318690b4909460321074ba73857185b2532153768273826072b73240918690b490749043907190946032102153768273826072439140919781b05185215321869094603210b198a897 box21998_15_gram21_run32_eq (box21998_15_gram21_run64_eq))

def box21998_15_gram21 : Tree 12 := .close 88 0x8074706484726072709140919781849074904280946074ba84a7719476826072b7324091978142318690b4909460321074ba73857185b2532153768273826072b73240918690b490749043907190946032102153768273826072439140919781b05185215321869094603210b198a897738571852153768271826082b83240919781768185215321869061909460913085107185b0939083b25321537182708260823251852153218690218081308520
private theorem box21998_15_gram21_checked : box21998_15_gram21.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box21998_15_gram21_run (by decide +kernel)

def box21998_15_gram19 : Tree 12 := .split 0 0x0 0 8 (154716053251767) box21998_15_gram20 box21998_15_gram21
private theorem box21998_15_gram19_checked : box21998_15_gram19.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram19_run box21998_15_gram19_left_eq box21998_15_gram19_right_eq box21998_15_gram20_checked box21998_15_gram21_checked

private def box21998_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram18_right.bind (run row21998Orientation.signs 10 0x8210218585328132853181202153325153212180))).map Grid.toRows)
private def box21998_15_gram22_run0 : Option (Grid 12) := box21998_15_gram22_run0Rows.map Grid.ofRows
private theorem box21998_15_gram22_run0_eq : (box21998_15_gram18_right.bind (run row21998Orientation.signs 10 0x8210218585328132853181202153325153212180)) = box21998_15_gram22_run0 := by decide +kernel

private theorem box21998_15_gram22_run : box21998_15_gram18_right.bind (run row21998Orientation.signs 10 0x8210218585328132853181202153325153212180) = box21998_15_gram22_run0 :=
  box21998_15_gram22_run0_eq

def box21998_15_gram22 : Tree 12 := .close 10 0x8210218585328132853181202153325153212180
private theorem box21998_15_gram22_checked : box21998_15_gram22.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box21998_15_gram22_run (by decide +kernel)

def box21998_15_gram18 : Tree 12 := .split 2 0x90839180 2 8 (94566645884707) box21998_15_gram19 box21998_15_gram22
private theorem box21998_15_gram18_checked : box21998_15_gram18.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram18_run box21998_15_gram18_left_eq box21998_15_gram18_right_eq box21998_15_gram19_checked box21998_15_gram22_checked

def box21998_15_gram16 : Tree 12 := .split 1 0x7152 0 8 (143719492372233) box21998_15_gram17 box21998_15_gram18
theorem box21998_15_gram16_checked : box21998_15_gram16.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram16_run box21998_15_gram16_left_eq box21998_15_gram16_right_eq box21998_15_gram17_checked box21998_15_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
