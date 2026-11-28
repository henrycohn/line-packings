module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram718_run : box27686_4_gram717_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram717_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram717_left

private def box27686_4_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram717_left 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram718_left : Option (Grid 12) := box27686_4_gram718_leftRows.map Grid.ofRows
private theorem box27686_4_gram718_left_eq : splitChild? row27686Orientation.signs box27686_4_gram717_left 0 0 1 7 (-86612758542121) false = box27686_4_gram718_left := by decide +kernel

private def box27686_4_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram717_left 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram718_right : Option (Grid 12) := box27686_4_gram718_rightRows.map Grid.ofRows
private theorem box27686_4_gram718_right_eq : splitChild? row27686Orientation.signs box27686_4_gram717_left 0 0 1 7 (-86612758542121) true = box27686_4_gram718_right := by decide +kernel

private def box27686_4_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram718_left.bind (run row27686Orientation.signs 5 0xa9745073a47175317031))).map Grid.toRows)
private def box27686_4_gram719_run0 : Option (Grid 12) := box27686_4_gram719_run0Rows.map Grid.ofRows
private theorem box27686_4_gram719_run0_eq : (box27686_4_gram718_left.bind (run row27686Orientation.signs 5 0xa9745073a47175317031)) = box27686_4_gram719_run0 := by decide +kernel

private theorem box27686_4_gram719_run : box27686_4_gram718_left.bind (run row27686Orientation.signs 5 0xa9745073a47175317031) = box27686_4_gram719_run0 :=
  box27686_4_gram719_run0_eq

private def box27686_4_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram719_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram719_left : Option (Grid 12) := box27686_4_gram719_leftRows.map Grid.ofRows
private theorem box27686_4_gram719_left_eq : splitChild? row27686Orientation.signs box27686_4_gram719_run0 0 0 1 10 (133852244287610) false = box27686_4_gram719_left := by decide +kernel

private def box27686_4_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram719_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram719_right : Option (Grid 12) := box27686_4_gram719_rightRows.map Grid.ofRows
private theorem box27686_4_gram719_right_eq : splitChild? row27686Orientation.signs box27686_4_gram719_run0 0 0 1 10 (133852244287610) true = box27686_4_gram719_right := by decide +kernel

private def box27686_4_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram719_left.bind (run row27686Orientation.signs 9 0xa9834351a3415471435175a154a1a471a051))).map Grid.toRows)
private def box27686_4_gram720_run0 : Option (Grid 12) := box27686_4_gram720_run0Rows.map Grid.ofRows
private theorem box27686_4_gram720_run0_eq : (box27686_4_gram719_left.bind (run row27686Orientation.signs 9 0xa9834351a3415471435175a154a1a471a051)) = box27686_4_gram720_run0 := by decide +kernel

private theorem box27686_4_gram720_run : box27686_4_gram719_left.bind (run row27686Orientation.signs 9 0xa9834351a3415471435175a154a1a471a051) = box27686_4_gram720_run0 :=
  box27686_4_gram720_run0_eq

private def box27686_4_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram720_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram720_left : Option (Grid 12) := box27686_4_gram720_leftRows.map Grid.ofRows
private theorem box27686_4_gram720_left_eq : splitChild? row27686Orientation.signs box27686_4_gram720_run0 0 0 3 7 (71572960896630) false = box27686_4_gram720_left := by decide +kernel

private def box27686_4_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram720_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram720_right : Option (Grid 12) := box27686_4_gram720_rightRows.map Grid.ofRows
private theorem box27686_4_gram720_right_eq : splitChild? row27686Orientation.signs box27686_4_gram720_run0 0 0 3 7 (71572960896630) true = box27686_4_gram720_right := by decide +kernel

private def box27686_4_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram720_left.bind (run row27686Orientation.signs 32 0x93a8a39898a3a983a34198a0a490a940a0848493a983807398a087a084a0984084a58493a98385738073a940983087a3a0738073a34154314031537143717031))).map Grid.toRows)
private def box27686_4_gram721_run0 : Option (Grid 12) := box27686_4_gram721_run0Rows.map Grid.ofRows
private theorem box27686_4_gram721_run0_eq : (box27686_4_gram720_left.bind (run row27686Orientation.signs 32 0x93a8a39898a3a983a34198a0a490a940a0848493a983807398a087a084a0984084a58493a98385738073a940983087a3a0738073a34154314031537143717031)) = box27686_4_gram721_run0 := by decide +kernel

private theorem box27686_4_gram721_run : box27686_4_gram720_left.bind (run row27686Orientation.signs 32 0x93a8a39898a3a983a34198a0a490a940a0848493a983807398a087a084a0984084a58493a98385738073a940983087a3a0738073a34154314031537143717031) = box27686_4_gram721_run0 :=
  box27686_4_gram721_run0_eq

def box27686_4_gram721 : Tree 12 := .close 32 0x93a8a39898a3a983a34198a0a490a940a0848493a983807398a087a084a0984084a58493a98385738073a940983087a3a0738073a34154314031537143717031
private theorem box27686_4_gram721_checked : box27686_4_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram720_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram721_run (by decide +kernel)

private def box27686_4_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram720_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a07380734371873175317031))).map Grid.toRows)
private def box27686_4_gram722_run0 : Option (Grid 12) := box27686_4_gram722_run0Rows.map Grid.ofRows
private theorem box27686_4_gram722_run0_eq : (box27686_4_gram720_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a07380734371873175317031)) = box27686_4_gram722_run0 := by decide +kernel

private theorem box27686_4_gram722_run : box27686_4_gram720_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a07380734371873175317031) = box27686_4_gram722_run0 :=
  box27686_4_gram722_run0_eq

def box27686_4_gram722 : Tree 12 := .close 14 0xa094a98398a0a940984084a7a3758493a07380734371873175317031
private theorem box27686_4_gram722_checked : box27686_4_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram720_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram722_run (by decide +kernel)

def box27686_4_gram720 : Tree 12 := .split 9 0xa9834351a3415471435175a154a1a471a051 3 7 (71572960896630) box27686_4_gram721 box27686_4_gram722
private theorem box27686_4_gram720_checked : box27686_4_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram719_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram720_run box27686_4_gram720_left_eq box27686_4_gram720_right_eq box27686_4_gram721_checked box27686_4_gram722_checked

private def box27686_4_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram719_right.bind (run row27686Orientation.signs 32 0x403143a7a490403143a7a49087a3a983a073a34198a0a94098408073435184a7a37587a38493a983a073547153714351a3414031a375437575a154a1a471a051))).map Grid.toRows)
private def box27686_4_gram723_run0 : Option (Grid 12) := box27686_4_gram723_run0Rows.map Grid.ofRows
private theorem box27686_4_gram723_run0_eq : (box27686_4_gram719_right.bind (run row27686Orientation.signs 32 0x403143a7a490403143a7a49087a3a983a073a34198a0a94098408073435184a7a37587a38493a983a073547153714351a3414031a375437575a154a1a471a051)) = box27686_4_gram723_run0 := by decide +kernel

private theorem box27686_4_gram723_run : box27686_4_gram719_right.bind (run row27686Orientation.signs 32 0x403143a7a490403143a7a49087a3a983a073a34198a0a94098408073435184a7a37587a38493a983a073547153714351a3414031a375437575a154a1a471a051) = box27686_4_gram723_run0 :=
  box27686_4_gram723_run0_eq

private def box27686_4_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram723_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram723_left : Option (Grid 12) := box27686_4_gram723_leftRows.map Grid.ofRows
private theorem box27686_4_gram723_left_eq : splitChild? row27686Orientation.signs box27686_4_gram723_run0 0 0 3 7 (71572960896630) false = box27686_4_gram723_left := by decide +kernel

private def box27686_4_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram723_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram723_right : Option (Grid 12) := box27686_4_gram723_rightRows.map Grid.ofRows
private theorem box27686_4_gram723_right_eq : splitChild? row27686Orientation.signs box27686_4_gram723_run0 0 0 3 7 (71572960896630) true = box27686_4_gram723_right := by decide +kernel

private def box27686_4_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram723_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19843a7a375917498a375a390a3b793b1938193a9839783a2739173a07380735371a341a490a940b39843a7a375917498a397a387a375a390a3a983a341403198a084a032a0a490a94043a7a375a273a073807353717031a490))).map Grid.toRows)
private def box27686_4_gram724_run0 : Option (Grid 12) := box27686_4_gram724_run0Rows.map Grid.ofRows
private theorem box27686_4_gram724_run0_eq : (box27686_4_gram723_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19843a7a375917498a375a390a3b793b1938193a9839783a2739173a07380735371a341a490a940b39843a7a375917498a397a387a375a390a3a983a341403198a084a032a0a490a94043a7a375a273a073807353717031a490)) = box27686_4_gram724_run0 := by decide +kernel

private def box27686_4_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram724_run0.bind (run row27686Orientation.signs 27 0x52b6b265b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19843a7a375917498a375a390a3b793b1938193a9839783a273))).map Grid.toRows)
private def box27686_4_gram724_run32 : Option (Grid 12) := box27686_4_gram724_run32Rows.map Grid.ofRows
private theorem box27686_4_gram724_run32_eq : (box27686_4_gram724_run0.bind (run row27686Orientation.signs 27 0x52b6b265b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19843a7a375917498a375a390a3b793b1938193a9839783a273)) = box27686_4_gram724_run32 := by decide +kernel

private theorem box27686_4_gram724_run : box27686_4_gram723_left.bind (run row27686Orientation.signs 59 0x52b6b265b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19843a7a375917498a375a390a3b793b1938193a9839783a2739173a07380735371a341a490a940b39843a7a375917498a397a387a375a390a3a983a341403198a084a032a0a490a94043a7a375a273a073807353717031a490) = box27686_4_gram724_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x52b6b265b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19843a7a375917498a375a390a3b793b1938193a9839783a2739173a07380735371a341a490a940b39843a7a375917498a397a387a375a390a3a983a341403198a084a032a0a490a94043a7a375a273a073807353717031a490 box27686_4_gram724_run0_eq (box27686_4_gram724_run32_eq)

def box27686_4_gram724 : Tree 12 := .close 59 0x52b6b265b2a3b573a2735273ba81b7818741a34132a0849080a9b398b19843a7a375917498a375a390a3b793b1938193a9839783a2739173a07380735371a341a490a940b39843a7a375917498a397a387a375a390a3a983a341403198a084a032a0a490a94043a7a375a273a073807353717031a490
private theorem box27686_4_gram724_checked : box27686_4_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram723_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram724_run (by decide +kernel)

private def box27686_4_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram723_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_4_gram725_run0 : Option (Grid 12) := box27686_4_gram725_run0Rows.map Grid.ofRows
private theorem box27686_4_gram725_run0_eq : (box27686_4_gram723_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_4_gram725_run0 := by decide +kernel

private theorem box27686_4_gram725_run : box27686_4_gram723_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_4_gram725_run0 :=
  box27686_4_gram725_run0_eq

def box27686_4_gram725 : Tree 12 := .close 2 0x71a57531
private theorem box27686_4_gram725_checked : box27686_4_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram723_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram725_run (by decide +kernel)

def box27686_4_gram723 : Tree 12 := .split 32 0x403143a7a490403143a7a49087a3a983a073a34198a0a94098408073435184a7a37587a38493a983a073547153714351a3414031a375437575a154a1a471a051 3 7 (71572960896630) box27686_4_gram724 box27686_4_gram725
private theorem box27686_4_gram723_checked : box27686_4_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram719_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram723_run box27686_4_gram723_left_eq box27686_4_gram723_right_eq box27686_4_gram724_checked box27686_4_gram725_checked

def box27686_4_gram719 : Tree 12 := .split 5 0xa9745073a47175317031 1 10 (133852244287610) box27686_4_gram720 box27686_4_gram723
private theorem box27686_4_gram719_checked : box27686_4_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram718_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram719_run box27686_4_gram719_left_eq box27686_4_gram719_right_eq box27686_4_gram720_checked box27686_4_gram723_checked

private def box27686_4_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram718_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031))).map Grid.toRows)
private def box27686_4_gram726_run0 : Option (Grid 12) := box27686_4_gram726_run0Rows.map Grid.ofRows
private theorem box27686_4_gram726_run0_eq : (box27686_4_gram718_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031)) = box27686_4_gram726_run0 := by decide +kernel

private theorem box27686_4_gram726_run : box27686_4_gram718_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031) = box27686_4_gram726_run0 :=
  box27686_4_gram726_run0_eq

private def box27686_4_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram726_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram726_left : Option (Grid 12) := box27686_4_gram726_leftRows.map Grid.ofRows
private theorem box27686_4_gram726_left_eq : splitChild? row27686Orientation.signs box27686_4_gram726_run0 0 0 1 10 (133852244287610) false = box27686_4_gram726_left := by decide +kernel

private def box27686_4_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram726_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram726_right : Option (Grid 12) := box27686_4_gram726_rightRows.map Grid.ofRows
private theorem box27686_4_gram726_right_eq : splitChild? row27686Orientation.signs box27686_4_gram726_run0 0 0 1 10 (133852244287610) true = box27686_4_gram726_right := by decide +kernel

private def box27686_4_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram726_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_4_gram727_run0 : Option (Grid 12) := box27686_4_gram727_run0Rows.map Grid.ofRows
private theorem box27686_4_gram727_run0_eq : (box27686_4_gram726_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_4_gram727_run0 := by decide +kernel

private theorem box27686_4_gram727_run : box27686_4_gram726_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_4_gram727_run0 :=
  box27686_4_gram727_run0_eq

private def box27686_4_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram727_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram727_left : Option (Grid 12) := box27686_4_gram727_leftRows.map Grid.ofRows
private theorem box27686_4_gram727_left_eq : splitChild? row27686Orientation.signs box27686_4_gram727_run0 0 0 3 7 (71572960896630) false = box27686_4_gram727_left := by decide +kernel

private def box27686_4_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram727_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram727_right : Option (Grid 12) := box27686_4_gram727_rightRows.map Grid.ofRows
private theorem box27686_4_gram727_right_eq : splitChild? row27686Orientation.signs box27686_4_gram727_run0 0 0 3 7 (71572960896630) true = box27686_4_gram727_right := by decide +kernel

private def box27686_4_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram727_left.bind (run row27686Orientation.signs 9 0x984084938430807387a3a3414031a3714371))).map Grid.toRows)
private def box27686_4_gram728_run0 : Option (Grid 12) := box27686_4_gram728_run0Rows.map Grid.ofRows
private theorem box27686_4_gram728_run0_eq : (box27686_4_gram727_left.bind (run row27686Orientation.signs 9 0x984084938430807387a3a3414031a3714371)) = box27686_4_gram728_run0 := by decide +kernel

private theorem box27686_4_gram728_run : box27686_4_gram727_left.bind (run row27686Orientation.signs 9 0x984084938430807387a3a3414031a3714371) = box27686_4_gram728_run0 :=
  box27686_4_gram728_run0_eq

private def box27686_4_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram728_run0 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram728_left : Option (Grid 12) := box27686_4_gram728_leftRows.map Grid.ofRows
private theorem box27686_4_gram728_left_eq : splitChild? row27686Orientation.signs box27686_4_gram728_run0 0 0 1 7 (-74802887105749) false = box27686_4_gram728_left := by decide +kernel

private def box27686_4_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram728_run0 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram728_right : Option (Grid 12) := box27686_4_gram728_rightRows.map Grid.ofRows
private theorem box27686_4_gram728_right_eq : splitChild? row27686Orientation.signs box27686_4_gram728_run0 0 0 1 7 (-74802887105749) true = box27686_4_gram728_right := by decide +kernel

private def box27686_4_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram728_left.bind (run row27686Orientation.signs 12 0xa094a983a34198a0a9409840a983a0738073a47143717031))).map Grid.toRows)
private def box27686_4_gram729_run0 : Option (Grid 12) := box27686_4_gram729_run0Rows.map Grid.ofRows
private theorem box27686_4_gram729_run0_eq : (box27686_4_gram728_left.bind (run row27686Orientation.signs 12 0xa094a983a34198a0a9409840a983a0738073a47143717031)) = box27686_4_gram729_run0 := by decide +kernel

private theorem box27686_4_gram729_run : box27686_4_gram728_left.bind (run row27686Orientation.signs 12 0xa094a983a34198a0a9409840a983a0738073a47143717031) = box27686_4_gram729_run0 :=
  box27686_4_gram729_run0_eq

def box27686_4_gram729 : Tree 12 := .close 12 0xa094a983a34198a0a9409840a983a0738073a47143717031
private theorem box27686_4_gram729_checked : box27686_4_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram728_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram729_run (by decide +kernel)

private def box27686_4_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram728_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b781874132a0b398b19884a781a7a387b794a0849174b193819397839873807387a1874184a0a49097409140b39880a4917498a384938193a9839783a07380739843847153718741a341403198a084a084903270a940981087a380a38493a983a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram730_run0 : Option (Grid 12) := box27686_4_gram730_run0Rows.map Grid.ofRows
private theorem box27686_4_gram730_run0_eq : (box27686_4_gram728_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b781874132a0b398b19884a781a7a387b794a0849174b193819397839873807387a1874184a0a49097409140b39880a4917498a384938193a9839783a07380739843847153718741a341403198a084a084903270a940981087a380a38493a983a073914375a1a471a37143717031)) = box27686_4_gram730_run0 := by decide +kernel

private def box27686_4_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram730_run0.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273ba81b781874132a0b398b19884a781a7a387b794a0849174b193819397839873807387a1874184a0a49097409140b398))).map Grid.toRows)
private def box27686_4_gram730_run32 : Option (Grid 12) := box27686_4_gram730_run32Rows.map Grid.ofRows
private theorem box27686_4_gram730_run32_eq : (box27686_4_gram730_run0.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273ba81b781874132a0b398b19884a781a7a387b794a0849174b193819397839873807387a1874184a0a49097409140b398)) = box27686_4_gram730_run32 := by decide +kernel

private theorem box27686_4_gram730_run : box27686_4_gram728_right.bind (run row27686Orientation.signs 61 0x52b6b2a3b573a2735273ba81b781874132a0b398b19884a781a7a387b794a0849174b193819397839873807387a1874184a0a49097409140b39880a4917498a384938193a9839783a07380739843847153718741a341403198a084a084903270a940981087a380a38493a983a073914375a1a471a37143717031) = box27686_4_gram730_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x52b6b2a3b573a2735273ba81b781874132a0b398b19884a781a7a387b794a0849174b193819397839873807387a1874184a0a49097409140b39880a4917498a384938193a9839783a07380739843847153718741a341403198a084a084903270a940981087a380a38493a983a073914375a1a471a37143717031 box27686_4_gram730_run0_eq (box27686_4_gram730_run32_eq)

def box27686_4_gram730 : Tree 12 := .close 61 0x52b6b2a3b573a2735273ba81b781874132a0b398b19884a781a7a387b794a0849174b193819397839873807387a1874184a0a49097409140b39880a4917498a384938193a9839783a07380739843847153718741a341403198a084a084903270a940981087a380a38493a983a073914375a1a471a37143717031
private theorem box27686_4_gram730_checked : box27686_4_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram728_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram730_run (by decide +kernel)

def box27686_4_gram728 : Tree 12 := .split 9 0x984084938430807387a3a3414031a3714371 1 7 (-74802887105749) box27686_4_gram729 box27686_4_gram730
private theorem box27686_4_gram728_checked : box27686_4_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram727_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram728_run box27686_4_gram728_left_eq box27686_4_gram728_right_eq box27686_4_gram729_checked box27686_4_gram730_checked

private def box27686_4_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram727_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_4_gram731_run0 : Option (Grid 12) := box27686_4_gram731_run0Rows.map Grid.ofRows
private theorem box27686_4_gram731_run0_eq : (box27686_4_gram727_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_4_gram731_run0 := by decide +kernel

private theorem box27686_4_gram731_run : box27686_4_gram727_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_4_gram731_run0 :=
  box27686_4_gram731_run0_eq

private def box27686_4_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram731_run0 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram731_left : Option (Grid 12) := box27686_4_gram731_leftRows.map Grid.ofRows
private theorem box27686_4_gram731_left_eq : splitChild? row27686Orientation.signs box27686_4_gram731_run0 0 0 1 7 (-74802887105749) false = box27686_4_gram731_left := by decide +kernel

private def box27686_4_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram731_run0 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram731_right : Option (Grid 12) := box27686_4_gram731_rightRows.map Grid.ofRows
private theorem box27686_4_gram731_right_eq : splitChild? row27686Orientation.signs box27686_4_gram731_run0 0 0 1 7 (-74802887105749) true = box27686_4_gram731_right := by decide +kernel

private def box27686_4_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram731_left.bind (run row27686Orientation.signs 18 0xa0848493807387a1403198a084a0a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_4_gram732_run0 : Option (Grid 12) := box27686_4_gram732_run0Rows.map Grid.ofRows
private theorem box27686_4_gram732_run0_eq : (box27686_4_gram731_left.bind (run row27686Orientation.signs 18 0xa0848493807387a1403198a084a0a940984084a787a380a38493a073a471a37143717031)) = box27686_4_gram732_run0 := by decide +kernel

private theorem box27686_4_gram732_run : box27686_4_gram731_left.bind (run row27686Orientation.signs 18 0xa0848493807387a1403198a084a0a940984084a787a380a38493a073a471a37143717031) = box27686_4_gram732_run0 :=
  box27686_4_gram732_run0_eq

def box27686_4_gram732 : Tree 12 := .close 18 0xa0848493807387a1403198a084a0a940984084a787a380a38493a073a471a37143717031
private theorem box27686_4_gram732_checked : box27686_4_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram731_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram732_run (by decide +kernel)

private def box27686_4_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram731_right.bind (run row27686Orientation.signs 23 0x93a8a39898a0a980a94080a4a0848493807387a198a084a0a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_4_gram733_run0 : Option (Grid 12) := box27686_4_gram733_run0Rows.map Grid.ofRows
private theorem box27686_4_gram733_run0_eq : (box27686_4_gram731_right.bind (run row27686Orientation.signs 23 0x93a8a39898a0a980a94080a4a0848493807387a198a084a0a940984084a787a380a38493a073a471a37143717031)) = box27686_4_gram733_run0 := by decide +kernel

private theorem box27686_4_gram733_run : box27686_4_gram731_right.bind (run row27686Orientation.signs 23 0x93a8a39898a0a980a94080a4a0848493807387a198a084a0a940984084a787a380a38493a073a471a37143717031) = box27686_4_gram733_run0 :=
  box27686_4_gram733_run0_eq

def box27686_4_gram733 : Tree 12 := .close 23 0x93a8a39898a0a980a94080a4a0848493807387a198a084a0a940984084a787a380a38493a073a471a37143717031
private theorem box27686_4_gram733_checked : box27686_4_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram731_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram733_run (by decide +kernel)

def box27686_4_gram731 : Tree 12 := .split 2 0x40314371 1 7 (-74802887105749) box27686_4_gram732 box27686_4_gram733
private theorem box27686_4_gram731_checked : box27686_4_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram727_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram731_run box27686_4_gram731_left_eq box27686_4_gram731_right_eq box27686_4_gram732_checked box27686_4_gram733_checked

def box27686_4_gram727 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (71572960896630) box27686_4_gram728 box27686_4_gram731
private theorem box27686_4_gram727_checked : box27686_4_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram726_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram727_run box27686_4_gram727_left_eq box27686_4_gram727_right_eq box27686_4_gram728_checked box27686_4_gram731_checked

private def box27686_4_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram726_right.bind (run row27686Orientation.signs 2 0x923075a1))).map Grid.toRows)
private def box27686_4_gram734_run0 : Option (Grid 12) := box27686_4_gram734_run0Rows.map Grid.ofRows
private theorem box27686_4_gram734_run0_eq : (box27686_4_gram726_right.bind (run row27686Orientation.signs 2 0x923075a1)) = box27686_4_gram734_run0 := by decide +kernel

private theorem box27686_4_gram734_run : box27686_4_gram726_right.bind (run row27686Orientation.signs 2 0x923075a1) = box27686_4_gram734_run0 :=
  box27686_4_gram734_run0_eq

private def box27686_4_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram734_run0 0 0 3 7 (71572960896630) false).map Grid.toRows)
private def box27686_4_gram734_left : Option (Grid 12) := box27686_4_gram734_leftRows.map Grid.ofRows
private theorem box27686_4_gram734_left_eq : splitChild? row27686Orientation.signs box27686_4_gram734_run0 0 0 3 7 (71572960896630) false = box27686_4_gram734_left := by decide +kernel

private def box27686_4_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram734_run0 0 0 3 7 (71572960896630) true).map Grid.toRows)
private def box27686_4_gram734_right : Option (Grid 12) := box27686_4_gram734_rightRows.map Grid.ofRows
private theorem box27686_4_gram734_right_eq : splitChild? row27686Orientation.signs box27686_4_gram734_run0 0 0 3 7 (71572960896630) true = box27686_4_gram734_right := by decide +kernel

private theorem box27686_4_gram735_run : box27686_4_gram734_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram734_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram734_left

private def box27686_4_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram734_left 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram735_left : Option (Grid 12) := box27686_4_gram735_leftRows.map Grid.ofRows
private theorem box27686_4_gram735_left_eq : splitChild? row27686Orientation.signs box27686_4_gram734_left 0 0 1 7 (-74802887105749) false = box27686_4_gram735_left := by decide +kernel

private def box27686_4_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram734_left 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram735_right : Option (Grid 12) := box27686_4_gram735_rightRows.map Grid.ofRows
private theorem box27686_4_gram735_right_eq : splitChild? row27686Orientation.signs box27686_4_gram734_left 0 0 1 7 (-74802887105749) true = box27686_4_gram735_right := by decide +kernel

private def box27686_4_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram735_left.bind (run row27686Orientation.signs 32 0x8193984084a78073874184a78793849381939873a94098409740914084a787a38493a3414031984084a787a38493a073807350739143a471a371437197317031))).map Grid.toRows)
private def box27686_4_gram736_run0 : Option (Grid 12) := box27686_4_gram736_run0Rows.map Grid.ofRows
private theorem box27686_4_gram736_run0_eq : (box27686_4_gram735_left.bind (run row27686Orientation.signs 32 0x8193984084a78073874184a78793849381939873a94098409740914084a787a38493a3414031984084a787a38493a073807350739143a471a371437197317031)) = box27686_4_gram736_run0 := by decide +kernel

private theorem box27686_4_gram736_run : box27686_4_gram735_left.bind (run row27686Orientation.signs 32 0x8193984084a78073874184a78793849381939873a94098409740914084a787a38493a3414031984084a787a38493a073807350739143a471a371437197317031) = box27686_4_gram736_run0 :=
  box27686_4_gram736_run0_eq

private def box27686_4_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram736_run0 0 0 1 10 (145662115723982) false).map Grid.toRows)
private def box27686_4_gram736_left : Option (Grid 12) := box27686_4_gram736_leftRows.map Grid.ofRows
private theorem box27686_4_gram736_left_eq : splitChild? row27686Orientation.signs box27686_4_gram736_run0 0 0 1 10 (145662115723982) false = box27686_4_gram736_left := by decide +kernel

private def box27686_4_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram736_run0 0 0 1 10 (145662115723982) true).map Grid.toRows)
private def box27686_4_gram736_right : Option (Grid 12) := box27686_4_gram736_rightRows.map Grid.ofRows
private theorem box27686_4_gram736_right_eq : splitChild? row27686Orientation.signs box27686_4_gram736_run0 0 0 1 10 (145662115723982) true = box27686_4_gram736_right := by decide +kernel

private def box27686_4_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram736_left.bind (run row27686Orientation.signs 15 0x409884a7a49790a480a4a084a98397839873807387a1a471a0518741a341))).map Grid.toRows)
private def box27686_4_gram737_run0 : Option (Grid 12) := box27686_4_gram737_run0Rows.map Grid.ofRows
private theorem box27686_4_gram737_run0_eq : (box27686_4_gram736_left.bind (run row27686Orientation.signs 15 0x409884a7a49790a480a4a084a98397839873807387a1a471a0518741a341)) = box27686_4_gram737_run0 := by decide +kernel

private theorem box27686_4_gram737_run : box27686_4_gram736_left.bind (run row27686Orientation.signs 15 0x409884a7a49790a480a4a084a98397839873807387a1a471a0518741a341) = box27686_4_gram737_run0 :=
  box27686_4_gram737_run0_eq

def box27686_4_gram737 : Tree 12 := .close 15 0x409884a7a49790a480a4a084a98397839873807387a1a471a0518741a341
private theorem box27686_4_gram737_checked : box27686_4_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram736_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram737_run (by decide +kernel)

private def box27686_4_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram736_right.bind (run row27686Orientation.signs 13 0x93a898a3a983a341a940984043a790a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_4_gram738_run0 : Option (Grid 12) := box27686_4_gram738_run0Rows.map Grid.ofRows
private theorem box27686_4_gram738_run0_eq : (box27686_4_gram736_right.bind (run row27686Orientation.signs 13 0x93a898a3a983a341a940984043a790a3a983a073a471a051a341)) = box27686_4_gram738_run0 := by decide +kernel

private theorem box27686_4_gram738_run : box27686_4_gram736_right.bind (run row27686Orientation.signs 13 0x93a898a3a983a341a940984043a790a3a983a073a471a051a341) = box27686_4_gram738_run0 :=
  box27686_4_gram738_run0_eq

def box27686_4_gram738 : Tree 12 := .close 13 0x93a898a3a983a341a940984043a790a3a983a073a471a051a341
private theorem box27686_4_gram738_checked : box27686_4_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram736_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram738_run (by decide +kernel)

def box27686_4_gram736 : Tree 12 := .split 32 0x8193984084a78073874184a78793849381939873a94098409740914084a787a38493a3414031984084a787a38493a073807350739143a471a371437197317031 1 10 (145662115723982) box27686_4_gram737 box27686_4_gram738
private theorem box27686_4_gram736_checked : box27686_4_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram735_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram736_run box27686_4_gram736_left_eq box27686_4_gram736_right_eq box27686_4_gram737_checked box27686_4_gram738_checked

private def box27686_4_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram735_right.bind (run row27686Orientation.signs 20 0x5031a940984084a787a363725371a34140313270a07380735073a07275a1a471a371437197317031))).map Grid.toRows)
private def box27686_4_gram739_run0 : Option (Grid 12) := box27686_4_gram739_run0Rows.map Grid.ofRows
private theorem box27686_4_gram739_run0_eq : (box27686_4_gram735_right.bind (run row27686Orientation.signs 20 0x5031a940984084a787a363725371a34140313270a07380735073a07275a1a471a371437197317031)) = box27686_4_gram739_run0 := by decide +kernel

private theorem box27686_4_gram739_run : box27686_4_gram735_right.bind (run row27686Orientation.signs 20 0x5031a940984084a787a363725371a34140313270a07380735073a07275a1a471a371437197317031) = box27686_4_gram739_run0 :=
  box27686_4_gram739_run0_eq

private def box27686_4_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram739_run0 0 0 1 10 (145662115723982) false).map Grid.toRows)
private def box27686_4_gram739_left : Option (Grid 12) := box27686_4_gram739_leftRows.map Grid.ofRows
private theorem box27686_4_gram739_left_eq : splitChild? row27686Orientation.signs box27686_4_gram739_run0 0 0 1 10 (145662115723982) false = box27686_4_gram739_left := by decide +kernel

private def box27686_4_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram739_run0 0 0 1 10 (145662115723982) true).map Grid.toRows)
private def box27686_4_gram739_right : Option (Grid 12) := box27686_4_gram739_rightRows.map Grid.ofRows
private theorem box27686_4_gram739_right_eq : splitChild? row27686Orientation.signs box27686_4_gram739_run0 0 0 1 10 (145662115723982) true = box27686_4_gram739_right := by decide +kernel

private def box27686_4_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram739_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b7929740b398b79498a392a390a3a983a34198a092a0a94080a3a983a2735273a471a371a051))).map Grid.toRows)
private def box27686_4_gram740_run0 : Option (Grid 12) := box27686_4_gram740_run0Rows.map Grid.ofRows
private theorem box27686_4_gram740_run0_eq : (box27686_4_gram739_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b7929740b398b79498a392a390a3a983a34198a092a0a94080a3a983a2735273a471a371a051)) = box27686_4_gram740_run0 := by decide +kernel

private theorem box27686_4_gram740_run : box27686_4_gram739_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b7929740b398b79498a392a390a3a983a34198a092a0a94080a3a983a2735273a471a371a051) = box27686_4_gram740_run0 :=
  box27686_4_gram740_run0_eq

def box27686_4_gram740 : Tree 12 := .close 22 0x52b6b2a3b573b7929740b398b79498a392a390a3a983a34198a092a0a94080a3a983a2735273a471a371a051
private theorem box27686_4_gram740_checked : box27686_4_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram739_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram740_run (by decide +kernel)

private def box27686_4_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram739_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a586a5987385736352967195718741a62132a0a9409740914084a721a761a597a387a390a384938193a9839873a27352732173a653914363525371a341403132a0a9409840974084a743a7a67587a390a380a3a983a273527375a1a471a051a341))).map Grid.toRows)
private def box27686_4_gram741_run0 : Option (Grid 12) := box27686_4_gram741_run0Rows.map Grid.ofRows
private theorem box27686_4_gram741_run0_eq : (box27686_4_gram739_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a586a5987385736352967195718741a62132a0a9409740914084a721a761a597a387a390a384938193a9839873a27352732173a653914363525371a341403132a0a9409840974084a743a7a67587a390a380a3a983a273527375a1a471a051a341)) = box27686_4_gram741_run0 := by decide +kernel

private def box27686_4_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram741_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b696a586a5987385736352967195718741a62132a0a9409740914084a721a761a597a3))).map Grid.toRows)
private def box27686_4_gram741_run32 : Option (Grid 12) := box27686_4_gram741_run32Rows.map Grid.ofRows
private theorem box27686_4_gram741_run32_eq : (box27686_4_gram741_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b696a586a5987385736352967195718741a62132a0a9409740914084a721a761a597a3)) = box27686_4_gram741_run32 := by decide +kernel

private theorem box27686_4_gram741_run : box27686_4_gram739_right.bind (run row27686Orientation.signs 53 0x63b996b8b39898b696a586a5987385736352967195718741a62132a0a9409740914084a721a761a597a387a390a384938193a9839873a27352732173a653914363525371a341403132a0a9409840974084a743a7a67587a390a380a3a983a273527375a1a471a051a341) = box27686_4_gram741_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b696a586a5987385736352967195718741a62132a0a9409740914084a721a761a597a387a390a384938193a9839873a27352732173a653914363525371a341403132a0a9409840974084a743a7a67587a390a380a3a983a273527375a1a471a051a341 box27686_4_gram741_run0_eq (box27686_4_gram741_run32_eq)

def box27686_4_gram741 : Tree 12 := .close 53 0x63b996b8b39898b696a586a5987385736352967195718741a62132a0a9409740914084a721a761a597a387a390a384938193a9839873a27352732173a653914363525371a341403132a0a9409840974084a743a7a67587a390a380a3a983a273527375a1a471a051a341
private theorem box27686_4_gram741_checked : box27686_4_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram739_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram741_run (by decide +kernel)

def box27686_4_gram739 : Tree 12 := .split 20 0x5031a940984084a787a363725371a34140313270a07380735073a07275a1a471a371437197317031 1 10 (145662115723982) box27686_4_gram740 box27686_4_gram741
private theorem box27686_4_gram739_checked : box27686_4_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram735_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram739_run box27686_4_gram739_left_eq box27686_4_gram739_right_eq box27686_4_gram740_checked box27686_4_gram741_checked

def box27686_4_gram735 : Tree 12 := .split 0 0x0 1 7 (-74802887105749) box27686_4_gram736 box27686_4_gram739
private theorem box27686_4_gram735_checked : box27686_4_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram734_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram735_run box27686_4_gram735_left_eq box27686_4_gram735_right_eq box27686_4_gram736_checked box27686_4_gram739_checked

private def box27686_4_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram734_right.bind (run row27686Orientation.signs 4 0xa051507397535371))).map Grid.toRows)
private def box27686_4_gram742_run0 : Option (Grid 12) := box27686_4_gram742_run0Rows.map Grid.ofRows
private theorem box27686_4_gram742_run0_eq : (box27686_4_gram734_right.bind (run row27686Orientation.signs 4 0xa051507397535371)) = box27686_4_gram742_run0 := by decide +kernel

private theorem box27686_4_gram742_run : box27686_4_gram734_right.bind (run row27686Orientation.signs 4 0xa051507397535371) = box27686_4_gram742_run0 :=
  box27686_4_gram742_run0_eq

private def box27686_4_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram742_run0 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram742_left : Option (Grid 12) := box27686_4_gram742_leftRows.map Grid.ofRows
private theorem box27686_4_gram742_left_eq : splitChild? row27686Orientation.signs box27686_4_gram742_run0 0 0 1 7 (-74802887105749) false = box27686_4_gram742_left := by decide +kernel

private def box27686_4_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram742_run0 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram742_right : Option (Grid 12) := box27686_4_gram742_rightRows.map Grid.ofRows
private theorem box27686_4_gram742_right_eq : splitChild? row27686Orientation.signs box27686_4_gram742_run0 0 0 1 7 (-74802887105749) true = box27686_4_gram742_right := by decide +kernel

private def box27686_4_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram742_left.bind (run row27686Orientation.signs 32 0xa953a382956296719571976182617621762086b960a996b861a5819391739672a621862192a082a0a940984082a761a58193978391738073765363728741a62184a061a587a392a38193a98397839873a27352732173a073807376536372327097409140a37587a3849353717051a3415031403198a0a940984084a7a37587a38493a0738073914375a1a471a37153714371327175317031))).map Grid.toRows)
private def box27686_4_gram743_run0 : Option (Grid 12) := box27686_4_gram743_run0Rows.map Grid.ofRows
private theorem box27686_4_gram743_run0_eq : (box27686_4_gram742_left.bind (run row27686Orientation.signs 32 0xa953a382956296719571976182617621762086b960a996b861a5819391739672a621862192a082a0a940984082a761a58193978391738073765363728741a62184a061a587a392a38193a98397839873a27352732173a073807376536372327097409140a37587a3849353717051a3415031403198a0a940984084a7a37587a38493a0738073914375a1a471a37153714371327175317031)) = box27686_4_gram743_run0 := by decide +kernel

private def box27686_4_gram743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram743_run0.bind (run row27686Orientation.signs 32 0xa953a382956296719571976182617621762086b960a996b861a5819391739672a621862192a082a0a940984082a761a58193978391738073765363728741a62184a061a587a392a38193a98397839873a27352732173a073))).map Grid.toRows)
private def box27686_4_gram743_run32 : Option (Grid 12) := box27686_4_gram743_run32Rows.map Grid.ofRows
private theorem box27686_4_gram743_run32_eq : (box27686_4_gram743_run0.bind (run row27686Orientation.signs 32 0xa953a382956296719571976182617621762086b960a996b861a5819391739672a621862192a082a0a940984082a761a58193978391738073765363728741a62184a061a587a392a38193a98397839873a27352732173a073)) = box27686_4_gram743_run32 := by decide +kernel

private def box27686_4_gram743_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram743_run32.bind (run row27686Orientation.signs 12 0xa953a382956296719571976182617621762086b960a996b8))).map Grid.toRows)
private def box27686_4_gram743_run64 : Option (Grid 12) := box27686_4_gram743_run64Rows.map Grid.ofRows
private theorem box27686_4_gram743_run64_eq : (box27686_4_gram743_run32.bind (run row27686Orientation.signs 12 0xa953a382956296719571976182617621762086b960a996b8)) = box27686_4_gram743_run64 := by decide +kernel

private theorem box27686_4_gram743_run : box27686_4_gram742_left.bind (run row27686Orientation.signs 76 0xa953a382956296719571976182617621762086b960a996b861a5819391739672a621862192a082a0a940984082a761a58193978391738073765363728741a62184a061a587a392a38193a98397839873a27352732173a073807376536372327097409140a37587a3849353717051a3415031403198a0a940984084a7a37587a38493a0738073914375a1a471a37153714371327175317031) = box27686_4_gram743_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xa953a382956296719571976182617621762086b960a996b861a5819391739672a621862192a082a0a940984082a761a58193978391738073765363728741a62184a061a587a392a38193a98397839873a27352732173a073807376536372327097409140a37587a3849353717051a3415031403198a0a940984084a7a37587a38493a0738073914375a1a471a37153714371327175317031 box27686_4_gram743_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xa953a382956296719571976182617621762086b960a996b861a5819391739672a621862192a082a0a940984082a761a58193978391738073765363728741a62184a061a587a392a38193a98397839873a27352732173a073 box27686_4_gram743_run32_eq (box27686_4_gram743_run64_eq))

def box27686_4_gram743 : Tree 12 := .close 76 0xa953a382956296719571976182617621762086b960a996b861a5819391739672a621862192a082a0a940984082a761a58193978391738073765363728741a62184a061a587a392a38193a98397839873a27352732173a073807376536372327097409140a37587a3849353717051a3415031403198a0a940984084a7a37587a38493a0738073914375a1a471a37153714371327175317031
private theorem box27686_4_gram743_checked : box27686_4_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram742_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram743_run (by decide +kernel)

private def box27686_4_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram742_right.bind (run row27686Orientation.signs 20 0x874184a084939840974084935031403184a03270984084a743a787a3a0738073a471a37143717031))).map Grid.toRows)
private def box27686_4_gram744_run0 : Option (Grid 12) := box27686_4_gram744_run0Rows.map Grid.ofRows
private theorem box27686_4_gram744_run0_eq : (box27686_4_gram742_right.bind (run row27686Orientation.signs 20 0x874184a084939840974084935031403184a03270984084a743a787a3a0738073a471a37143717031)) = box27686_4_gram744_run0 := by decide +kernel

private theorem box27686_4_gram744_run : box27686_4_gram742_right.bind (run row27686Orientation.signs 20 0x874184a084939840974084935031403184a03270984084a743a787a3a0738073a471a37143717031) = box27686_4_gram744_run0 :=
  box27686_4_gram744_run0_eq

private def box27686_4_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram744_run0 0 0 1 10 (145662115723982) false).map Grid.toRows)
private def box27686_4_gram744_left : Option (Grid 12) := box27686_4_gram744_leftRows.map Grid.ofRows
private theorem box27686_4_gram744_left_eq : splitChild? row27686Orientation.signs box27686_4_gram744_run0 0 0 1 10 (145662115723982) false = box27686_4_gram744_left := by decide +kernel

private def box27686_4_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram744_run0 0 0 1 10 (145662115723982) true).map Grid.toRows)
private def box27686_4_gram744_right : Option (Grid 12) := box27686_4_gram744_rightRows.map Grid.ofRows
private theorem box27686_4_gram744_right_eq : splitChild? row27686Orientation.signs box27686_4_gram744_run0 0 0 1 10 (145662115723982) true = box27686_4_gram744_right := by decide +kernel

private def box27686_4_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram744_left.bind (run row27686Orientation.signs 32 0x7152753252b6b2a3b573a27352732173b79292a03270a9409740b398b79498a390a3a9839783a2737051a341a940984084a787a380a3879375a1a471a371a0519840))).map Grid.toRows)
private def box27686_4_gram745_run0 : Option (Grid 12) := box27686_4_gram745_run0Rows.map Grid.ofRows
private theorem box27686_4_gram745_run0_eq : (box27686_4_gram744_left.bind (run row27686Orientation.signs 32 0x7152753252b6b2a3b573a27352732173b79292a03270a9409740b398b79498a390a3a9839783a2737051a341a940984084a787a380a3879375a1a471a371a0519840)) = box27686_4_gram745_run0 := by decide +kernel

private def box27686_4_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram745_run0.bind (run row27686Orientation.signs 1 0x7152))).map Grid.toRows)
private def box27686_4_gram745_run32 : Option (Grid 12) := box27686_4_gram745_run32Rows.map Grid.ofRows
private theorem box27686_4_gram745_run32_eq : (box27686_4_gram745_run0.bind (run row27686Orientation.signs 1 0x7152)) = box27686_4_gram745_run32 := by decide +kernel

private theorem box27686_4_gram745_run : box27686_4_gram744_left.bind (run row27686Orientation.signs 33 0x7152753252b6b2a3b573a27352732173b79292a03270a9409740b398b79498a390a3a9839783a2737051a341a940984084a787a380a3879375a1a471a371a0519840) = box27686_4_gram745_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x7152753252b6b2a3b573a27352732173b79292a03270a9409740b398b79498a390a3a9839783a2737051a341a940984084a787a380a3879375a1a471a371a0519840 box27686_4_gram745_run0_eq (box27686_4_gram745_run32_eq)

def box27686_4_gram745 : Tree 12 := .close 33 0x7152753252b6b2a3b573a27352732173b79292a03270a9409740b398b79498a390a3a9839783a2737051a341a940984084a787a380a3879375a1a471a371a0519840
private theorem box27686_4_gram745_checked : box27686_4_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram744_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram745_run (by decide +kernel)

private def box27686_4_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram744_right.bind (run row27686Orientation.signs 32 0x409884a798b686a5967587a398738573807395718741a341a621762184a09740213043a732a761a587a3849381939873a273a073807395439143904376a2a341534154314031a62132a09840213084a743a732a761a5a67587a3a27375a154a1a471a051a341))).map Grid.toRows)
private def box27686_4_gram746_run0 : Option (Grid 12) := box27686_4_gram746_run0Rows.map Grid.ofRows
private theorem box27686_4_gram746_run0_eq : (box27686_4_gram744_right.bind (run row27686Orientation.signs 32 0x409884a798b686a5967587a398738573807395718741a341a621762184a09740213043a732a761a587a3849381939873a273a073807395439143904376a2a341534154314031a62132a09840213084a743a732a761a5a67587a3a27375a154a1a471a051a341)) = box27686_4_gram746_run0 := by decide +kernel

private def box27686_4_gram746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram746_run0.bind (run row27686Orientation.signs 19 0x409884a798b686a5967587a398738573807395718741a341a621762184a09740213043a732a7))).map Grid.toRows)
private def box27686_4_gram746_run32 : Option (Grid 12) := box27686_4_gram746_run32Rows.map Grid.ofRows
private theorem box27686_4_gram746_run32_eq : (box27686_4_gram746_run0.bind (run row27686Orientation.signs 19 0x409884a798b686a5967587a398738573807395718741a341a621762184a09740213043a732a7)) = box27686_4_gram746_run32 := by decide +kernel

private theorem box27686_4_gram746_run : box27686_4_gram744_right.bind (run row27686Orientation.signs 51 0x409884a798b686a5967587a398738573807395718741a341a621762184a09740213043a732a761a587a3849381939873a273a073807395439143904376a2a341534154314031a62132a09840213084a743a732a761a5a67587a3a27375a154a1a471a051a341) = box27686_4_gram746_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409884a798b686a5967587a398738573807395718741a341a621762184a09740213043a732a761a587a3849381939873a273a073807395439143904376a2a341534154314031a62132a09840213084a743a732a761a5a67587a3a27375a154a1a471a051a341 box27686_4_gram746_run0_eq (box27686_4_gram746_run32_eq)

def box27686_4_gram746 : Tree 12 := .close 51 0x409884a798b686a5967587a398738573807395718741a341a621762184a09740213043a732a761a587a3849381939873a273a073807395439143904376a2a341534154314031a62132a09840213084a743a732a761a5a67587a3a27375a154a1a471a051a341
private theorem box27686_4_gram746_checked : box27686_4_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram744_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram746_run (by decide +kernel)

def box27686_4_gram744 : Tree 12 := .split 20 0x874184a084939840974084935031403184a03270984084a743a787a3a0738073a471a37143717031 1 10 (145662115723982) box27686_4_gram745 box27686_4_gram746
private theorem box27686_4_gram744_checked : box27686_4_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram742_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram744_run box27686_4_gram744_left_eq box27686_4_gram744_right_eq box27686_4_gram745_checked box27686_4_gram746_checked

def box27686_4_gram742 : Tree 12 := .split 4 0xa051507397535371 1 7 (-74802887105749) box27686_4_gram743 box27686_4_gram744
private theorem box27686_4_gram742_checked : box27686_4_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram734_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram742_run box27686_4_gram742_left_eq box27686_4_gram742_right_eq box27686_4_gram743_checked box27686_4_gram744_checked

def box27686_4_gram734 : Tree 12 := .split 2 0x923075a1 3 7 (71572960896630) box27686_4_gram735 box27686_4_gram742
private theorem box27686_4_gram734_checked : box27686_4_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram726_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram734_run box27686_4_gram734_left_eq box27686_4_gram734_right_eq box27686_4_gram735_checked box27686_4_gram742_checked

def box27686_4_gram726 : Tree 12 := .split 6 0x4351a9419541a47154717031 1 10 (133852244287610) box27686_4_gram727 box27686_4_gram734
private theorem box27686_4_gram726_checked : box27686_4_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram718_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram726_run box27686_4_gram726_left_eq box27686_4_gram726_right_eq box27686_4_gram727_checked box27686_4_gram734_checked

def box27686_4_gram718 : Tree 12 := .split 0 0x0 1 7 (-86612758542121) box27686_4_gram719 box27686_4_gram726
theorem box27686_4_gram718_checked : box27686_4_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram717_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram718_run box27686_4_gram718_left_eq box27686_4_gram718_right_eq box27686_4_gram719_checked box27686_4_gram726_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
