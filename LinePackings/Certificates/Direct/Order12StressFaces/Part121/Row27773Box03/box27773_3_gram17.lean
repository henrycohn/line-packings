module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box03.Bounds

/-! # Gram checks for row 27773 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram1_right.bind (run row27773Orientation.signs 32 0x81326132a281827182317321502121303210a2836372437260728132703282714251a3215321213052103210a2838132a2818271823121303210a28381328271213032107642a371732121303210))).map Grid.toRows)
private def box27773_3_gram17_run0 : Option (Grid 12) := box27773_3_gram17_run0Rows.map Grid.ofRows
private theorem box27773_3_gram17_run0_eq : (box27773_3_gram1_right.bind (run row27773Orientation.signs 32 0x81326132a281827182317321502121303210a2836372437260728132703282714251a3215321213052103210a2838132a2818271823121303210a28381328271213032107642a371732121303210)) = box27773_3_gram17_run0 := by decide +kernel

private def box27773_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram17_run0.bind (run row27773Orientation.signs 7 0x81326132a2818271823173215021))).map Grid.toRows)
private def box27773_3_gram17_run32 : Option (Grid 12) := box27773_3_gram17_run32Rows.map Grid.ofRows
private theorem box27773_3_gram17_run32_eq : (box27773_3_gram17_run0.bind (run row27773Orientation.signs 7 0x81326132a2818271823173215021)) = box27773_3_gram17_run32 := by decide +kernel

private theorem box27773_3_gram17_run : box27773_3_gram1_right.bind (run row27773Orientation.signs 39 0x81326132a281827182317321502121303210a2836372437260728132703282714251a3215321213052103210a2838132a2818271823121303210a28381328271213032107642a371732121303210) = box27773_3_gram17_run32 :=
  run_from_eq row27773Orientation.signs 32 7 0x81326132a281827182317321502121303210a2836372437260728132703282714251a3215321213052103210a2838132a2818271823121303210a28381328271213032107642a371732121303210 box27773_3_gram17_run0_eq (box27773_3_gram17_run32_eq)

private def box27773_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram17_run32 0 0 0 5 (67786330623225) false).map Grid.toRows)
private def box27773_3_gram17_left : Option (Grid 12) := box27773_3_gram17_leftRows.map Grid.ofRows
private theorem box27773_3_gram17_left_eq : splitChild? row27773Orientation.signs box27773_3_gram17_run32 0 0 0 5 (67786330623225) false = box27773_3_gram17_left := by decide +kernel

private def box27773_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram17_run32 0 0 0 5 (67786330623225) true).map Grid.toRows)
private def box27773_3_gram17_right : Option (Grid 12) := box27773_3_gram17_rightRows.map Grid.ofRows
private theorem box27773_3_gram17_right_eq : splitChild? row27773Orientation.signs box27773_3_gram17_run32 0 0 0 5 (67786330623225) true = box27773_3_gram17_right := by decide +kernel

private def box27773_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram17_left.bind (run row27773Orientation.signs 32 0x96baa6b9a9b6a674a76476326321a950a450964096baa6b961a7a9b6a06560a4a0839053a3527632a621a321a950a45063509640954096baa6b9a9b6a2b660a5a0839053a621a321a95096509640954061a7a2b660a5a065b264a08390536072a3527632a78142314031a621a32170214350a6409540a475a2657154a0839053a3526352615260427532a781435142514031a32153218021435095405210))).map Grid.toRows)
private def box27773_3_gram18_run0 : Option (Grid 12) := box27773_3_gram18_run0Rows.map Grid.ofRows
private theorem box27773_3_gram18_run0_eq : (box27773_3_gram17_left.bind (run row27773Orientation.signs 32 0x96baa6b9a9b6a674a76476326321a950a450964096baa6b961a7a9b6a06560a4a0839053a3527632a621a321a950a45063509640954096baa6b9a9b6a2b660a5a0839053a621a321a95096509640954061a7a2b660a5a065b264a08390536072a3527632a78142314031a621a32170214350a6409540a475a2657154a0839053a3526352615260427532a781435142514031a32153218021435095405210)) = box27773_3_gram18_run0 := by decide +kernel

private def box27773_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram18_run0.bind (run row27773Orientation.signs 32 0x96baa6b9a9b6a674a76476326321a950a450964096baa6b961a7a9b6a06560a4a0839053a3527632a621a321a950a45063509640954096baa6b9a9b6a2b660a5a0839053a621a321a95096509640954061a7a2b660a5a065b264a0839053))).map Grid.toRows)
private def box27773_3_gram18_run32 : Option (Grid 12) := box27773_3_gram18_run32Rows.map Grid.ofRows
private theorem box27773_3_gram18_run32_eq : (box27773_3_gram18_run0.bind (run row27773Orientation.signs 32 0x96baa6b9a9b6a674a76476326321a950a450964096baa6b961a7a9b6a06560a4a0839053a3527632a621a321a950a45063509640954096baa6b9a9b6a2b660a5a0839053a621a321a95096509640954061a7a2b660a5a065b264a0839053)) = box27773_3_gram18_run32 := by decide +kernel

private def box27773_3_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram18_run32.bind (run row27773Orientation.signs 15 0x96baa6b9a9b6a674a76476326321a950a450964096baa6b961a7a9b6a065))).map Grid.toRows)
private def box27773_3_gram18_run64 : Option (Grid 12) := box27773_3_gram18_run64Rows.map Grid.ofRows
private theorem box27773_3_gram18_run64_eq : (box27773_3_gram18_run32.bind (run row27773Orientation.signs 15 0x96baa6b9a9b6a674a76476326321a950a450964096baa6b961a7a9b6a065)) = box27773_3_gram18_run64 := by decide +kernel

private theorem box27773_3_gram18_run : box27773_3_gram17_left.bind (run row27773Orientation.signs 79 0x96baa6b9a9b6a674a76476326321a950a450964096baa6b961a7a9b6a06560a4a0839053a3527632a621a321a950a45063509640954096baa6b9a9b6a2b660a5a0839053a621a321a95096509640954061a7a2b660a5a065b264a08390536072a3527632a78142314031a621a32170214350a6409540a475a2657154a0839053a3526352615260427532a781435142514031a32153218021435095405210) = box27773_3_gram18_run64 :=
  run_from_eq row27773Orientation.signs 32 47 0x96baa6b9a9b6a674a76476326321a950a450964096baa6b961a7a9b6a06560a4a0839053a3527632a621a321a950a45063509640954096baa6b9a9b6a2b660a5a0839053a621a321a95096509640954061a7a2b660a5a065b264a08390536072a3527632a78142314031a621a32170214350a6409540a475a2657154a0839053a3526352615260427532a781435142514031a32153218021435095405210 box27773_3_gram18_run0_eq (run_from_eq row27773Orientation.signs 32 15 0x96baa6b9a9b6a674a76476326321a950a450964096baa6b961a7a9b6a06560a4a0839053a3527632a621a321a950a45063509640954096baa6b9a9b6a2b660a5a0839053a621a321a95096509640954061a7a2b660a5a065b264a0839053 box27773_3_gram18_run32_eq (box27773_3_gram18_run64_eq))

def box27773_3_gram18 : Tree 12 := .close 79 0x96baa6b9a9b6a674a76476326321a950a450964096baa6b961a7a9b6a06560a4a0839053a3527632a621a321a950a45063509640954096baa6b9a9b6a2b660a5a0839053a621a321a95096509640954061a7a2b660a5a065b264a08390536072a3527632a78142314031a621a32170214350a6409540a475a2657154a0839053a3526352615260427532a781435142514031a32153218021435095405210
private theorem box27773_3_gram18_checked : box27773_3_gram18.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box27773_3_gram18_run (by decide +kernel)

private def box27773_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram17_right.bind (run row27773Orientation.signs 16 0xa265a640a083a321a265a640a083a321a265a640a08360424251405180215210))).map Grid.toRows)
private def box27773_3_gram19_run0 : Option (Grid 12) := box27773_3_gram19_run0Rows.map Grid.ofRows
private theorem box27773_3_gram19_run0_eq : (box27773_3_gram17_right.bind (run row27773Orientation.signs 16 0xa265a640a083a321a265a640a083a321a265a640a08360424251405180215210)) = box27773_3_gram19_run0 := by decide +kernel

private theorem box27773_3_gram19_run : box27773_3_gram17_right.bind (run row27773Orientation.signs 16 0xa265a640a083a321a265a640a083a321a265a640a08360424251405180215210) = box27773_3_gram19_run0 :=
  box27773_3_gram19_run0_eq

private def box27773_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram19_run0 0 0 0 5 (90582202097115) false).map Grid.toRows)
private def box27773_3_gram19_left : Option (Grid 12) := box27773_3_gram19_leftRows.map Grid.ofRows
private theorem box27773_3_gram19_left_eq : splitChild? row27773Orientation.signs box27773_3_gram19_run0 0 0 0 5 (90582202097115) false = box27773_3_gram19_left := by decide +kernel

private def box27773_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_3_gram19_run0 0 0 0 5 (90582202097115) true).map Grid.toRows)
private def box27773_3_gram19_right : Option (Grid 12) := box27773_3_gram19_rightRows.map Grid.ofRows
private theorem box27773_3_gram19_right_eq : splitChild? row27773Orientation.signs box27773_3_gram19_run0 0 0 0 5 (90582202097115) true = box27773_3_gram19_right := by decide +kernel

private def box27773_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram19_left.bind (run row27773Orientation.signs 5 0x21a8a265a62161505210))).map Grid.toRows)
private def box27773_3_gram20_run0 : Option (Grid 12) := box27773_3_gram20_run0Rows.map Grid.ofRows
private theorem box27773_3_gram20_run0_eq : (box27773_3_gram19_left.bind (run row27773Orientation.signs 5 0x21a8a265a62161505210)) = box27773_3_gram20_run0 := by decide +kernel

private theorem box27773_3_gram20_run : box27773_3_gram19_left.bind (run row27773Orientation.signs 5 0x21a8a265a62161505210) = box27773_3_gram20_run0 :=
  box27773_3_gram20_run0_eq

def box27773_3_gram20 : Tree 12 := .close 5 0x21a8a265a62161505210
private theorem box27773_3_gram20_checked : box27773_3_gram20.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box27773_3_gram20_run (by decide +kernel)

private def box27773_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_3_gram19_right.bind (run row27773Orientation.signs 5 0x21a8a265a62161505210))).map Grid.toRows)
private def box27773_3_gram21_run0 : Option (Grid 12) := box27773_3_gram21_run0Rows.map Grid.ofRows
private theorem box27773_3_gram21_run0_eq : (box27773_3_gram19_right.bind (run row27773Orientation.signs 5 0x21a8a265a62161505210)) = box27773_3_gram21_run0 := by decide +kernel

private theorem box27773_3_gram21_run : box27773_3_gram19_right.bind (run row27773Orientation.signs 5 0x21a8a265a62161505210) = box27773_3_gram21_run0 :=
  box27773_3_gram21_run0_eq

def box27773_3_gram21 : Tree 12 := .close 5 0x21a8a265a62161505210
private theorem box27773_3_gram21_checked : box27773_3_gram21.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box27773_3_gram21_run (by decide +kernel)

def box27773_3_gram19 : Tree 12 := .split 16 0xa265a640a083a321a265a640a083a321a265a640a08360424251405180215210 0 5 (90582202097115) box27773_3_gram20 box27773_3_gram21
private theorem box27773_3_gram19_checked : box27773_3_gram19.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box27773_3_gram19_run box27773_3_gram19_left_eq box27773_3_gram19_right_eq box27773_3_gram20_checked box27773_3_gram21_checked

def box27773_3_gram17 : Tree 12 := .split 39 0x81326132a281827182317321502121303210a2836372437260728132703282714251a3215321213052103210a2838132a2818271823121303210a28381328271213032107642a371732121303210 0 5 (67786330623225) box27773_3_gram18 box27773_3_gram19
theorem box27773_3_gram17_checked : box27773_3_gram17.checkToFrom row27773Orientation.signs (fun _ => false) box27773_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27773_3_gram17_run box27773_3_gram17_left_eq box27773_3_gram17_right_eq box27773_3_gram18_checked box27773_3_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
