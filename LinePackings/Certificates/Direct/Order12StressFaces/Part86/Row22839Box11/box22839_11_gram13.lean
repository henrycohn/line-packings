module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11.Bounds

/-! # Gram checks for row 22839 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_11_gram13_run : box22839_11_gram11_right.bind (run row22839Orientation.signs 0 0x0) = box22839_11_gram11_right :=
  run_from_zero row22839Orientation.signs 0 box22839_11_gram11_right

private def box22839_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram11_right 0 0 4 5 (94287736538586) false).map Grid.toRows)
private def box22839_11_gram13_left : Option (Grid 12) := box22839_11_gram13_leftRows.map Grid.ofRows
private theorem box22839_11_gram13_left_eq : splitChild? row22839Orientation.signs box22839_11_gram11_right 0 0 4 5 (94287736538586) false = box22839_11_gram13_left := by decide +kernel

private def box22839_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram11_right 0 0 4 5 (94287736538586) true).map Grid.toRows)
private def box22839_11_gram13_right : Option (Grid 12) := box22839_11_gram13_rightRows.map Grid.ofRows
private theorem box22839_11_gram13_right_eq : splitChild? row22839Orientation.signs box22839_11_gram11_right 0 0 4 5 (94287736538586) true = box22839_11_gram13_right := by decide +kernel

private def box22839_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram13_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_11_gram14_run0 : Option (Grid 12) := box22839_11_gram14_run0Rows.map Grid.ofRows
private theorem box22839_11_gram14_run0_eq : (box22839_11_gram13_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_11_gram14_run0 := by decide +kernel

private theorem box22839_11_gram14_run : box22839_11_gram13_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_11_gram14_run0 :=
  box22839_11_gram14_run0_eq

private def box22839_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram14_run0 0 0 0 5 (190097087774079) false).map Grid.toRows)
private def box22839_11_gram14_left : Option (Grid 12) := box22839_11_gram14_leftRows.map Grid.ofRows
private theorem box22839_11_gram14_left_eq : splitChild? row22839Orientation.signs box22839_11_gram14_run0 0 0 0 5 (190097087774079) false = box22839_11_gram14_left := by decide +kernel

private def box22839_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram14_run0 0 0 0 5 (190097087774079) true).map Grid.toRows)
private def box22839_11_gram14_right : Option (Grid 12) := box22839_11_gram14_rightRows.map Grid.ofRows
private theorem box22839_11_gram14_right_eq : splitChild? row22839Orientation.signs box22839_11_gram14_run0 0 0 0 5 (190097087774079) true = box22839_11_gram14_right := by decide +kernel

private def box22839_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram14_left.bind (run row22839Orientation.signs 18 0x605275326490b460a574b054b0623210b265654060527532735140513250215065405310))).map Grid.toRows)
private def box22839_11_gram15_run0 : Option (Grid 12) := box22839_11_gram15_run0Rows.map Grid.ofRows
private theorem box22839_11_gram15_run0_eq : (box22839_11_gram14_left.bind (run row22839Orientation.signs 18 0x605275326490b460a574b054b0623210b265654060527532735140513250215065405310)) = box22839_11_gram15_run0 := by decide +kernel

private theorem box22839_11_gram15_run : box22839_11_gram14_left.bind (run row22839Orientation.signs 18 0x605275326490b460a574b054b0623210b265654060527532735140513250215065405310) = box22839_11_gram15_run0 :=
  box22839_11_gram15_run0_eq

private def box22839_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram15_run0 0 0 4 5 (83510461935948) false).map Grid.toRows)
private def box22839_11_gram15_left : Option (Grid 12) := box22839_11_gram15_leftRows.map Grid.ofRows
private theorem box22839_11_gram15_left_eq : splitChild? row22839Orientation.signs box22839_11_gram15_run0 0 0 4 5 (83510461935948) false = box22839_11_gram15_left := by decide +kernel

private def box22839_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram15_run0 0 0 4 5 (83510461935948) true).map Grid.toRows)
private def box22839_11_gram15_right : Option (Grid 12) := box22839_11_gram15_rightRows.map Grid.ofRows
private theorem box22839_11_gram15_right_eq : splitChild? row22839Orientation.signs box22839_11_gram15_run0 0 0 4 5 (83510461935948) true = box22839_11_gram15_right := by decide +kernel

private def box22839_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram15_left.bind (run row22839Orientation.signs 4 0x54bab465a5746540))).map Grid.toRows)
private def box22839_11_gram16_run0 : Option (Grid 12) := box22839_11_gram16_run0Rows.map Grid.ofRows
private theorem box22839_11_gram16_run0_eq : (box22839_11_gram15_left.bind (run row22839Orientation.signs 4 0x54bab465a5746540)) = box22839_11_gram16_run0 := by decide +kernel

private theorem box22839_11_gram16_run : box22839_11_gram15_left.bind (run row22839Orientation.signs 4 0x54bab465a5746540) = box22839_11_gram16_run0 :=
  box22839_11_gram16_run0_eq

def box22839_11_gram16 : Tree 12 := .close 4 0x54bab465a5746540
private theorem box22839_11_gram16_checked : box22839_11_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram16_run (by decide +kernel)

private def box22839_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram15_right.bind (run row22839Orientation.signs 11 0x54baa5b6a6b5b460a6406540a574b054a054a0434051))).map Grid.toRows)
private def box22839_11_gram17_run0 : Option (Grid 12) := box22839_11_gram17_run0Rows.map Grid.ofRows
private theorem box22839_11_gram17_run0_eq : (box22839_11_gram15_right.bind (run row22839Orientation.signs 11 0x54baa5b6a6b5b460a6406540a574b054a054a0434051)) = box22839_11_gram17_run0 := by decide +kernel

private theorem box22839_11_gram17_run : box22839_11_gram15_right.bind (run row22839Orientation.signs 11 0x54baa5b6a6b5b460a6406540a574b054a054a0434051) = box22839_11_gram17_run0 :=
  box22839_11_gram17_run0_eq

def box22839_11_gram17 : Tree 12 := .close 11 0x54baa5b6a6b5b460a6406540a574b054a054a0434051
private theorem box22839_11_gram17_checked : box22839_11_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram17_run (by decide +kernel)

def box22839_11_gram15 : Tree 12 := .split 18 0x605275326490b460a574b054b0623210b265654060527532735140513250215065405310 4 5 (83510461935948) box22839_11_gram16 box22839_11_gram17
private theorem box22839_11_gram15_checked : box22839_11_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram15_run box22839_11_gram15_left_eq box22839_11_gram15_right_eq box22839_11_gram16_checked box22839_11_gram17_checked

private def box22839_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram14_right.bind (run row22839Orientation.signs 7 0x7532649032102153405121505310))).map Grid.toRows)
private def box22839_11_gram18_run0 : Option (Grid 12) := box22839_11_gram18_run0Rows.map Grid.ofRows
private theorem box22839_11_gram18_run0_eq : (box22839_11_gram14_right.bind (run row22839Orientation.signs 7 0x7532649032102153405121505310)) = box22839_11_gram18_run0 := by decide +kernel

private theorem box22839_11_gram18_run : box22839_11_gram14_right.bind (run row22839Orientation.signs 7 0x7532649032102153405121505310) = box22839_11_gram18_run0 :=
  box22839_11_gram18_run0_eq

private def box22839_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram18_run0 0 0 4 5 (83510461935948) false).map Grid.toRows)
private def box22839_11_gram18_left : Option (Grid 12) := box22839_11_gram18_leftRows.map Grid.ofRows
private theorem box22839_11_gram18_left_eq : splitChild? row22839Orientation.signs box22839_11_gram18_run0 0 0 4 5 (83510461935948) false = box22839_11_gram18_left := by decide +kernel

private def box22839_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram18_run0 0 0 4 5 (83510461935948) true).map Grid.toRows)
private def box22839_11_gram18_right : Option (Grid 12) := box22839_11_gram18_rightRows.map Grid.ofRows
private theorem box22839_11_gram18_right_eq : splitChild? row22839Orientation.signs box22839_11_gram18_run0 0 0 4 5 (83510461935948) true = box22839_11_gram18_right := by decide +kernel

private def box22839_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram18_left.bind (run row22839Orientation.signs 20 0x54baa5b6a6b5b460b0546490b460a640b054b062b265a05460526540b4a5a574a043605240516540))).map Grid.toRows)
private def box22839_11_gram19_run0 : Option (Grid 12) := box22839_11_gram19_run0Rows.map Grid.ofRows
private theorem box22839_11_gram19_run0_eq : (box22839_11_gram18_left.bind (run row22839Orientation.signs 20 0x54baa5b6a6b5b460b0546490b460a640b054b062b265a05460526540b4a5a574a043605240516540)) = box22839_11_gram19_run0 := by decide +kernel

private theorem box22839_11_gram19_run : box22839_11_gram18_left.bind (run row22839Orientation.signs 20 0x54baa5b6a6b5b460b0546490b460a640b054b062b265a05460526540b4a5a574a043605240516540) = box22839_11_gram19_run0 :=
  box22839_11_gram19_run0_eq

def box22839_11_gram19 : Tree 12 := .close 20 0x54baa5b6a6b5b460b0546490b460a640b054b062b265a05460526540b4a5a574a043605240516540
private theorem box22839_11_gram19_checked : box22839_11_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram19_run (by decide +kernel)

private def box22839_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram18_right.bind (run row22839Orientation.signs 2 0xa5744051))).map Grid.toRows)
private def box22839_11_gram20_run0 : Option (Grid 12) := box22839_11_gram20_run0Rows.map Grid.ofRows
private theorem box22839_11_gram20_run0_eq : (box22839_11_gram18_right.bind (run row22839Orientation.signs 2 0xa5744051)) = box22839_11_gram20_run0 := by decide +kernel

private theorem box22839_11_gram20_run : box22839_11_gram18_right.bind (run row22839Orientation.signs 2 0xa5744051) = box22839_11_gram20_run0 :=
  box22839_11_gram20_run0_eq

private def box22839_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram20_run0 0 0 0 5 (199159100897893) false).map Grid.toRows)
private def box22839_11_gram20_left : Option (Grid 12) := box22839_11_gram20_leftRows.map Grid.ofRows
private theorem box22839_11_gram20_left_eq : splitChild? row22839Orientation.signs box22839_11_gram20_run0 0 0 0 5 (199159100897893) false = box22839_11_gram20_left := by decide +kernel

private def box22839_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram20_run0 0 0 0 5 (199159100897893) true).map Grid.toRows)
private def box22839_11_gram20_right : Option (Grid 12) := box22839_11_gram20_rightRows.map Grid.ofRows
private theorem box22839_11_gram20_right_eq : splitChild? row22839Orientation.signs box22839_11_gram20_run0 0 0 0 5 (199159100897893) true = box22839_11_gram20_right := by decide +kernel

private def box22839_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram20_left.bind (run row22839Orientation.signs 13 0x54bab460b054b0626490b265a574605275324051325065405310))).map Grid.toRows)
private def box22839_11_gram21_run0 : Option (Grid 12) := box22839_11_gram21_run0Rows.map Grid.ofRows
private theorem box22839_11_gram21_run0_eq : (box22839_11_gram20_left.bind (run row22839Orientation.signs 13 0x54bab460b054b0626490b265a574605275324051325065405310)) = box22839_11_gram21_run0 := by decide +kernel

private theorem box22839_11_gram21_run : box22839_11_gram20_left.bind (run row22839Orientation.signs 13 0x54bab460b054b0626490b265a574605275324051325065405310) = box22839_11_gram21_run0 :=
  box22839_11_gram21_run0_eq

def box22839_11_gram21 : Tree 12 := .close 13 0x54bab460b054b0626490b265a574605275324051325065405310
private theorem box22839_11_gram21_checked : box22839_11_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram21_run (by decide +kernel)

private def box22839_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram20_right.bind (run row22839Orientation.signs 32 0x409664b5b4a5a574605275326540321065baa5b6a6b521536052a6406540a5b6a6b5a574a054605275326490a64065403210a574a0542153a0436052753240513250215065405310))).map Grid.toRows)
private def box22839_11_gram22_run0 : Option (Grid 12) := box22839_11_gram22_run0Rows.map Grid.ofRows
private theorem box22839_11_gram22_run0_eq : (box22839_11_gram20_right.bind (run row22839Orientation.signs 32 0x409664b5b4a5a574605275326540321065baa5b6a6b521536052a6406540a5b6a6b5a574a054605275326490a64065403210a574a0542153a0436052753240513250215065405310)) = box22839_11_gram22_run0 := by decide +kernel

private def box22839_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram22_run0.bind (run row22839Orientation.signs 4 0x409664b5b4a5a574))).map Grid.toRows)
private def box22839_11_gram22_run32 : Option (Grid 12) := box22839_11_gram22_run32Rows.map Grid.ofRows
private theorem box22839_11_gram22_run32_eq : (box22839_11_gram22_run0.bind (run row22839Orientation.signs 4 0x409664b5b4a5a574)) = box22839_11_gram22_run32 := by decide +kernel

private theorem box22839_11_gram22_run : box22839_11_gram20_right.bind (run row22839Orientation.signs 36 0x409664b5b4a5a574605275326540321065baa5b6a6b521536052a6406540a5b6a6b5a574a054605275326490a64065403210a574a0542153a0436052753240513250215065405310) = box22839_11_gram22_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0x409664b5b4a5a574605275326540321065baa5b6a6b521536052a6406540a5b6a6b5a574a054605275326490a64065403210a574a0542153a0436052753240513250215065405310 box22839_11_gram22_run0_eq (box22839_11_gram22_run32_eq)

def box22839_11_gram22 : Tree 12 := .close 36 0x409664b5b4a5a574605275326540321065baa5b6a6b521536052a6406540a5b6a6b5a574a054605275326490a64065403210a574a0542153a0436052753240513250215065405310
private theorem box22839_11_gram22_checked : box22839_11_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram22_run (by decide +kernel)

def box22839_11_gram20 : Tree 12 := .split 2 0xa5744051 0 5 (199159100897893) box22839_11_gram21 box22839_11_gram22
private theorem box22839_11_gram20_checked : box22839_11_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram20_run box22839_11_gram20_left_eq box22839_11_gram20_right_eq box22839_11_gram21_checked box22839_11_gram22_checked

def box22839_11_gram18 : Tree 12 := .split 7 0x7532649032102153405121505310 4 5 (83510461935948) box22839_11_gram19 box22839_11_gram20
private theorem box22839_11_gram18_checked : box22839_11_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram18_run box22839_11_gram18_left_eq box22839_11_gram18_right_eq box22839_11_gram19_checked box22839_11_gram20_checked

def box22839_11_gram14 : Tree 12 := .split 2 0xa7434351 0 5 (190097087774079) box22839_11_gram15 box22839_11_gram18
private theorem box22839_11_gram14_checked : box22839_11_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram14_run box22839_11_gram14_left_eq box22839_11_gram14_right_eq box22839_11_gram15_checked box22839_11_gram18_checked

private theorem box22839_11_gram23_run : box22839_11_gram13_right.bind (run row22839Orientation.signs 0 0x0) = box22839_11_gram13_right :=
  run_from_zero row22839Orientation.signs 0 box22839_11_gram13_right

private def box22839_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram13_right 0 0 0 5 (190097087774079) false).map Grid.toRows)
private def box22839_11_gram23_left : Option (Grid 12) := box22839_11_gram23_leftRows.map Grid.ofRows
private theorem box22839_11_gram23_left_eq : splitChild? row22839Orientation.signs box22839_11_gram13_right 0 0 0 5 (190097087774079) false = box22839_11_gram23_left := by decide +kernel

private def box22839_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram13_right 0 0 0 5 (190097087774079) true).map Grid.toRows)
private def box22839_11_gram23_right : Option (Grid 12) := box22839_11_gram23_rightRows.map Grid.ofRows
private theorem box22839_11_gram23_right_eq : splitChild? row22839Orientation.signs box22839_11_gram13_right 0 0 0 5 (190097087774079) true = box22839_11_gram23_right := by decide +kernel

private def box22839_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram23_left.bind (run row22839Orientation.signs 25 0xb054b0627532b4603210b9a6b265b0626540b2656490654021303210a587a743a04360527351435140518531215065405310))).map Grid.toRows)
private def box22839_11_gram24_run0 : Option (Grid 12) := box22839_11_gram24_run0Rows.map Grid.ofRows
private theorem box22839_11_gram24_run0_eq : (box22839_11_gram23_left.bind (run row22839Orientation.signs 25 0xb054b0627532b4603210b9a6b265b0626540b2656490654021303210a587a743a04360527351435140518531215065405310)) = box22839_11_gram24_run0 := by decide +kernel

private theorem box22839_11_gram24_run : box22839_11_gram23_left.bind (run row22839Orientation.signs 25 0xb054b0627532b4603210b9a6b265b0626540b2656490654021303210a587a743a04360527351435140518531215065405310) = box22839_11_gram24_run0 :=
  box22839_11_gram24_run0_eq

private def box22839_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram24_run0 0 0 4 5 (105065011141223) false).map Grid.toRows)
private def box22839_11_gram24_left : Option (Grid 12) := box22839_11_gram24_leftRows.map Grid.ofRows
private theorem box22839_11_gram24_left_eq : splitChild? row22839Orientation.signs box22839_11_gram24_run0 0 0 4 5 (105065011141223) false = box22839_11_gram24_left := by decide +kernel

private def box22839_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram24_run0 0 0 4 5 (105065011141223) true).map Grid.toRows)
private def box22839_11_gram24_right : Option (Grid 12) := box22839_11_gram24_rightRows.map Grid.ofRows
private theorem box22839_11_gram24_right_eq : splitChild? row22839Orientation.signs box22839_11_gram24_run0 0 0 4 5 (105065011141223) true = box22839_11_gram24_right := by decide +kernel

private def box22839_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram24_left.bind (run row22839Orientation.signs 24 0x54baa5b6a6b5a574b46054baa5b6a6b5b054b460a6406540b054a0546490b460a574b054a743605243514051b4606540))).map Grid.toRows)
private def box22839_11_gram25_run0 : Option (Grid 12) := box22839_11_gram25_run0Rows.map Grid.ofRows
private theorem box22839_11_gram25_run0_eq : (box22839_11_gram24_left.bind (run row22839Orientation.signs 24 0x54baa5b6a6b5a574b46054baa5b6a6b5b054b460a6406540b054a0546490b460a574b054a743605243514051b4606540)) = box22839_11_gram25_run0 := by decide +kernel

private theorem box22839_11_gram25_run : box22839_11_gram24_left.bind (run row22839Orientation.signs 24 0x54baa5b6a6b5a574b46054baa5b6a6b5b054b460a6406540b054a0546490b460a574b054a743605243514051b4606540) = box22839_11_gram25_run0 :=
  box22839_11_gram25_run0_eq

def box22839_11_gram25 : Tree 12 := .close 24 0x54baa5b6a6b5a574b46054baa5b6a6b5b054b460a6406540b054a0546490b460a574b054a743605243514051b4606540
private theorem box22839_11_gram25_checked : box22839_11_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram25_run (by decide +kernel)

private def box22839_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram24_right.bind (run row22839Orientation.signs 32 0x84bab85484bab854b46084bab7a8a784b854b0546052b460654084bab854b0546490b46084bab854b054605284baa574b854b460654084baa784b854b054b46084bab895b0549853b960b46095408475b0544051b460))).map Grid.toRows)
private def box22839_11_gram26_run0 : Option (Grid 12) := box22839_11_gram26_run0Rows.map Grid.ofRows
private theorem box22839_11_gram26_run0_eq : (box22839_11_gram24_right.bind (run row22839Orientation.signs 32 0x84bab85484bab854b46084bab7a8a784b854b0546052b460654084bab854b0546490b46084bab854b054605284baa574b854b460654084baa784b854b054b46084bab895b0549853b960b46095408475b0544051b460)) = box22839_11_gram26_run0 := by decide +kernel

private def box22839_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram26_run0.bind (run row22839Orientation.signs 11 0x84bab85484bab854b46084bab7a8a784b854b0546052))).map Grid.toRows)
private def box22839_11_gram26_run32 : Option (Grid 12) := box22839_11_gram26_run32Rows.map Grid.ofRows
private theorem box22839_11_gram26_run32_eq : (box22839_11_gram26_run0.bind (run row22839Orientation.signs 11 0x84bab85484bab854b46084bab7a8a784b854b0546052)) = box22839_11_gram26_run32 := by decide +kernel

private theorem box22839_11_gram26_run : box22839_11_gram24_right.bind (run row22839Orientation.signs 43 0x84bab85484bab854b46084bab7a8a784b854b0546052b460654084bab854b0546490b46084bab854b054605284baa574b854b460654084baa784b854b054b46084bab895b0549853b960b46095408475b0544051b460) = box22839_11_gram26_run32 :=
  run_from_eq row22839Orientation.signs 32 11 0x84bab85484bab854b46084bab7a8a784b854b0546052b460654084bab854b0546490b46084bab854b054605284baa574b854b460654084baa784b854b054b46084bab895b0549853b960b46095408475b0544051b460 box22839_11_gram26_run0_eq (box22839_11_gram26_run32_eq)

private def box22839_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram26_run32 0 0 0 5 (181035074650265) false).map Grid.toRows)
private def box22839_11_gram26_left : Option (Grid 12) := box22839_11_gram26_leftRows.map Grid.ofRows
private theorem box22839_11_gram26_left_eq : splitChild? row22839Orientation.signs box22839_11_gram26_run32 0 0 0 5 (181035074650265) false = box22839_11_gram26_left := by decide +kernel

private def box22839_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram26_run32 0 0 0 5 (181035074650265) true).map Grid.toRows)
private def box22839_11_gram26_right : Option (Grid 12) := box22839_11_gram26_rightRows.map Grid.ofRows
private theorem box22839_11_gram26_right_eq : splitChild? row22839Orientation.signs box22839_11_gram26_run32 0 0 0 5 (181035074650265) true = box22839_11_gram26_right := by decide +kernel

private def box22839_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram26_left.bind (run row22839Orientation.signs 30 0x40b6b485b47585b4b8a4b7a4b0a4b854b754a0546490b46084bab4a8b7958475a574b854b05485739753605275327351405185313250954065405310))).map Grid.toRows)
private def box22839_11_gram27_run0 : Option (Grid 12) := box22839_11_gram27_run0Rows.map Grid.ofRows
private theorem box22839_11_gram27_run0_eq : (box22839_11_gram26_left.bind (run row22839Orientation.signs 30 0x40b6b485b47585b4b8a4b7a4b0a4b854b754a0546490b46084bab4a8b7958475a574b854b05485739753605275327351405185313250954065405310)) = box22839_11_gram27_run0 := by decide +kernel

private theorem box22839_11_gram27_run : box22839_11_gram26_left.bind (run row22839Orientation.signs 30 0x40b6b485b47585b4b8a4b7a4b0a4b854b754a0546490b46084bab4a8b7958475a574b854b05485739753605275327351405185313250954065405310) = box22839_11_gram27_run0 :=
  box22839_11_gram27_run0_eq

def box22839_11_gram27 : Tree 12 := .close 30 0x40b6b485b47585b4b8a4b7a4b0a4b854b754a0546490b46084bab4a8b7958475a574b854b05485739753605275327351405185313250954065405310
private theorem box22839_11_gram27_checked : box22839_11_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram27_run (by decide +kernel)

private def box22839_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram26_right.bind (run row22839Orientation.signs 16 0x54baa5b6a5747532a6b0b460a64065403210a6b5b054a0547351405121505310))).map Grid.toRows)
private def box22839_11_gram28_run0 : Option (Grid 12) := box22839_11_gram28_run0Rows.map Grid.ofRows
private theorem box22839_11_gram28_run0_eq : (box22839_11_gram26_right.bind (run row22839Orientation.signs 16 0x54baa5b6a5747532a6b0b460a64065403210a6b5b054a0547351405121505310)) = box22839_11_gram28_run0 := by decide +kernel

private theorem box22839_11_gram28_run : box22839_11_gram26_right.bind (run row22839Orientation.signs 16 0x54baa5b6a5747532a6b0b460a64065403210a6b5b054a0547351405121505310) = box22839_11_gram28_run0 :=
  box22839_11_gram28_run0_eq

def box22839_11_gram28 : Tree 12 := .close 16 0x54baa5b6a5747532a6b0b460a64065403210a6b5b054a0547351405121505310
private theorem box22839_11_gram28_checked : box22839_11_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram28_run (by decide +kernel)

def box22839_11_gram26 : Tree 12 := .split 43 0x84bab85484bab854b46084bab7a8a784b854b0546052b460654084bab854b0546490b46084bab854b054605284baa574b854b460654084baa784b854b054b46084bab895b0549853b960b46095408475b0544051b460 0 5 (181035074650265) box22839_11_gram27 box22839_11_gram28
private theorem box22839_11_gram26_checked : box22839_11_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram26_run box22839_11_gram26_left_eq box22839_11_gram26_right_eq box22839_11_gram27_checked box22839_11_gram28_checked

def box22839_11_gram24 : Tree 12 := .split 25 0xb054b0627532b4603210b9a6b265b0626540b2656490654021303210a587a743a04360527351435140518531215065405310 4 5 (105065011141223) box22839_11_gram25 box22839_11_gram26
private theorem box22839_11_gram24_checked : box22839_11_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram24_run box22839_11_gram24_left_eq box22839_11_gram24_right_eq box22839_11_gram25_checked box22839_11_gram26_checked

private def box22839_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram23_right.bind (run row22839Orientation.signs 4 0xa587753264904051))).map Grid.toRows)
private def box22839_11_gram29_run0 : Option (Grid 12) := box22839_11_gram29_run0Rows.map Grid.ofRows
private theorem box22839_11_gram29_run0_eq : (box22839_11_gram23_right.bind (run row22839Orientation.signs 4 0xa587753264904051)) = box22839_11_gram29_run0 := by decide +kernel

private theorem box22839_11_gram29_run : box22839_11_gram23_right.bind (run row22839Orientation.signs 4 0xa587753264904051) = box22839_11_gram29_run0 :=
  box22839_11_gram29_run0_eq

private def box22839_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram29_run0 0 0 4 5 (105065011141223) false).map Grid.toRows)
private def box22839_11_gram29_left : Option (Grid 12) := box22839_11_gram29_leftRows.map Grid.ofRows
private theorem box22839_11_gram29_left_eq : splitChild? row22839Orientation.signs box22839_11_gram29_run0 0 0 4 5 (105065011141223) false = box22839_11_gram29_left := by decide +kernel

private def box22839_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram29_run0 0 0 4 5 (105065011141223) true).map Grid.toRows)
private def box22839_11_gram29_right : Option (Grid 12) := box22839_11_gram29_rightRows.map Grid.ofRows
private theorem box22839_11_gram29_right_eq : splitChild? row22839Orientation.signs box22839_11_gram29_run0 0 0 4 5 (105065011141223) true = box22839_11_gram29_right := by decide +kernel

private def box22839_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram29_left.bind (run row22839Orientation.signs 3 0xa74343514051))).map Grid.toRows)
private def box22839_11_gram30_run0 : Option (Grid 12) := box22839_11_gram30_run0Rows.map Grid.ofRows
private theorem box22839_11_gram30_run0_eq : (box22839_11_gram29_left.bind (run row22839Orientation.signs 3 0xa74343514051)) = box22839_11_gram30_run0 := by decide +kernel

private theorem box22839_11_gram30_run : box22839_11_gram29_left.bind (run row22839Orientation.signs 3 0xa74343514051) = box22839_11_gram30_run0 :=
  box22839_11_gram30_run0_eq

private def box22839_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram30_run0 0 0 0 5 (199159100897893) false).map Grid.toRows)
private def box22839_11_gram30_left : Option (Grid 12) := box22839_11_gram30_leftRows.map Grid.ofRows
private theorem box22839_11_gram30_left_eq : splitChild? row22839Orientation.signs box22839_11_gram30_run0 0 0 0 5 (199159100897893) false = box22839_11_gram30_left := by decide +kernel

private def box22839_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram30_run0 0 0 0 5 (199159100897893) true).map Grid.toRows)
private def box22839_11_gram30_right : Option (Grid 12) := box22839_11_gram30_rightRows.map Grid.ofRows
private theorem box22839_11_gram30_right_eq : splitChild? row22839Orientation.signs box22839_11_gram30_run0 0 0 0 5 (199159100897893) true = box22839_11_gram30_right := by decide +kernel

private def box22839_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram30_left.bind (run row22839Orientation.signs 32 0x409664b5b4a5a574605265ba54baa5b6a6b5b460a6406540a5b6a6b5b054a054b06260526490b460a6406540b265a574a054b06260527532649065403210b265a574a743a043605275327351435140513250215065405310))).map Grid.toRows)
private def box22839_11_gram31_run0 : Option (Grid 12) := box22839_11_gram31_run0Rows.map Grid.ofRows
private theorem box22839_11_gram31_run0_eq : (box22839_11_gram30_left.bind (run row22839Orientation.signs 32 0x409664b5b4a5a574605265ba54baa5b6a6b5b460a6406540a5b6a6b5b054a054b06260526490b460a6406540b265a574a054b06260527532649065403210b265a574a743a043605275327351435140513250215065405310)) = box22839_11_gram31_run0 := by decide +kernel

private def box22839_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram31_run0.bind (run row22839Orientation.signs 12 0x409664b5b4a5a574605265ba54baa5b6a6b5b460a6406540))).map Grid.toRows)
private def box22839_11_gram31_run32 : Option (Grid 12) := box22839_11_gram31_run32Rows.map Grid.ofRows
private theorem box22839_11_gram31_run32_eq : (box22839_11_gram31_run0.bind (run row22839Orientation.signs 12 0x409664b5b4a5a574605265ba54baa5b6a6b5b460a6406540)) = box22839_11_gram31_run32 := by decide +kernel

private theorem box22839_11_gram31_run : box22839_11_gram30_left.bind (run row22839Orientation.signs 44 0x409664b5b4a5a574605265ba54baa5b6a6b5b460a6406540a5b6a6b5b054a054b06260526490b460a6406540b265a574a054b06260527532649065403210b265a574a743a043605275327351435140513250215065405310) = box22839_11_gram31_run32 :=
  run_from_eq row22839Orientation.signs 32 12 0x409664b5b4a5a574605265ba54baa5b6a6b5b460a6406540a5b6a6b5b054a054b06260526490b460a6406540b265a574a054b06260527532649065403210b265a574a743a043605275327351435140513250215065405310 box22839_11_gram31_run0_eq (box22839_11_gram31_run32_eq)

def box22839_11_gram31 : Tree 12 := .close 44 0x409664b5b4a5a574605265ba54baa5b6a6b5b460a6406540a5b6a6b5b054a054b06260526490b460a6406540b265a574a054b06260527532649065403210b265a574a743a043605275327351435140513250215065405310
private theorem box22839_11_gram31_checked : box22839_11_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram31_run (by decide +kernel)

private def box22839_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram30_right.bind (run row22839Orientation.signs 15 0xa57460527532649065403210215360523210215340513250215065405310))).map Grid.toRows)
private def box22839_11_gram32_run0 : Option (Grid 12) := box22839_11_gram32_run0Rows.map Grid.ofRows
private theorem box22839_11_gram32_run0_eq : (box22839_11_gram30_right.bind (run row22839Orientation.signs 15 0xa57460527532649065403210215360523210215340513250215065405310)) = box22839_11_gram32_run0 := by decide +kernel

private theorem box22839_11_gram32_run : box22839_11_gram30_right.bind (run row22839Orientation.signs 15 0xa57460527532649065403210215360523210215340513250215065405310) = box22839_11_gram32_run0 :=
  box22839_11_gram32_run0_eq

private def box22839_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram32_run0 0 0 4 5 (99676373839904) false).map Grid.toRows)
private def box22839_11_gram32_left : Option (Grid 12) := box22839_11_gram32_leftRows.map Grid.ofRows
private theorem box22839_11_gram32_left_eq : splitChild? row22839Orientation.signs box22839_11_gram32_run0 0 0 4 5 (99676373839904) false = box22839_11_gram32_left := by decide +kernel

private def box22839_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram32_run0 0 0 4 5 (99676373839904) true).map Grid.toRows)
private def box22839_11_gram32_right : Option (Grid 12) := box22839_11_gram32_rightRows.map Grid.ofRows
private theorem box22839_11_gram32_right_eq : splitChild? row22839Orientation.signs box22839_11_gram32_run0 0 0 4 5 (99676373839904) true = box22839_11_gram32_right := by decide +kernel

private def box22839_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram32_left.bind (run row22839Orientation.signs 30 0x309490646054649363526450654065baa5b6a6b56052a6406540a5b6a6b5a05460526490a6406540a574a754a054a043904360524351405164906540))).map Grid.toRows)
private def box22839_11_gram33_run0 : Option (Grid 12) := box22839_11_gram33_run0Rows.map Grid.ofRows
private theorem box22839_11_gram33_run0_eq : (box22839_11_gram32_left.bind (run row22839Orientation.signs 30 0x309490646054649363526450654065baa5b6a6b56052a6406540a5b6a6b5a05460526490a6406540a574a754a054a043904360524351405164906540)) = box22839_11_gram33_run0 := by decide +kernel

private theorem box22839_11_gram33_run : box22839_11_gram32_left.bind (run row22839Orientation.signs 30 0x309490646054649363526450654065baa5b6a6b56052a6406540a5b6a6b5a05460526490a6406540a574a754a054a043904360524351405164906540) = box22839_11_gram33_run0 :=
  box22839_11_gram33_run0_eq

def box22839_11_gram33 : Tree 12 := .close 30 0x309490646054649363526450654065baa5b6a6b56052a6406540a5b6a6b5a05460526490a6406540a574a754a054a043904360524351405164906540
private theorem box22839_11_gram33_checked : box22839_11_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram33_run (by decide +kernel)

private def box22839_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram32_right.bind (run row22839Orientation.signs 32 0xa475a5b4a754b4a0b46054baa5b6a6b5b0a4b0546052b4a0b46065baa5b6a6b5b4a5b05460526490a640a5b6a6b5b4a56540a5b6a6b5b04360526490a6406540b354a054605264906540b495a574a7549543a0439043605243514051649095406540))).map Grid.toRows)
private def box22839_11_gram34_run0 : Option (Grid 12) := box22839_11_gram34_run0Rows.map Grid.ofRows
private theorem box22839_11_gram34_run0_eq : (box22839_11_gram32_right.bind (run row22839Orientation.signs 32 0xa475a5b4a754b4a0b46054baa5b6a6b5b0a4b0546052b4a0b46065baa5b6a6b5b4a5b05460526490a640a5b6a6b5b4a56540a5b6a6b5b04360526490a6406540b354a054605264906540b495a574a7549543a0439043605243514051649095406540)) = box22839_11_gram34_run0 := by decide +kernel

private def box22839_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram34_run0.bind (run row22839Orientation.signs 17 0xa475a5b4a754b4a0b46054baa5b6a6b5b0a4b0546052b4a0b46065baa5b6a6b5b4a5))).map Grid.toRows)
private def box22839_11_gram34_run32 : Option (Grid 12) := box22839_11_gram34_run32Rows.map Grid.ofRows
private theorem box22839_11_gram34_run32_eq : (box22839_11_gram34_run0.bind (run row22839Orientation.signs 17 0xa475a5b4a754b4a0b46054baa5b6a6b5b0a4b0546052b4a0b46065baa5b6a6b5b4a5)) = box22839_11_gram34_run32 := by decide +kernel

private theorem box22839_11_gram34_run : box22839_11_gram32_right.bind (run row22839Orientation.signs 49 0xa475a5b4a754b4a0b46054baa5b6a6b5b0a4b0546052b4a0b46065baa5b6a6b5b4a5b05460526490a640a5b6a6b5b4a56540a5b6a6b5b04360526490a6406540b354a054605264906540b495a574a7549543a0439043605243514051649095406540) = box22839_11_gram34_run32 :=
  run_from_eq row22839Orientation.signs 32 17 0xa475a5b4a754b4a0b46054baa5b6a6b5b0a4b0546052b4a0b46065baa5b6a6b5b4a5b05460526490a640a5b6a6b5b4a56540a5b6a6b5b04360526490a6406540b354a054605264906540b495a574a7549543a0439043605243514051649095406540 box22839_11_gram34_run0_eq (box22839_11_gram34_run32_eq)

def box22839_11_gram34 : Tree 12 := .close 49 0xa475a5b4a754b4a0b46054baa5b6a6b5b0a4b0546052b4a0b46065baa5b6a6b5b4a5b05460526490a640a5b6a6b5b4a56540a5b6a6b5b04360526490a6406540b354a054605264906540b495a574a7549543a0439043605243514051649095406540
private theorem box22839_11_gram34_checked : box22839_11_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram34_run (by decide +kernel)

def box22839_11_gram32 : Tree 12 := .split 15 0xa57460527532649065403210215360523210215340513250215065405310 4 5 (99676373839904) box22839_11_gram33 box22839_11_gram34
private theorem box22839_11_gram32_checked : box22839_11_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram32_run box22839_11_gram32_left_eq box22839_11_gram32_right_eq box22839_11_gram33_checked box22839_11_gram34_checked

def box22839_11_gram30 : Tree 12 := .split 3 0xa74343514051 0 5 (199159100897893) box22839_11_gram31 box22839_11_gram32
private theorem box22839_11_gram30_checked : box22839_11_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram30_run box22839_11_gram30_left_eq box22839_11_gram30_right_eq box22839_11_gram31_checked box22839_11_gram32_checked

private theorem box22839_11_gram35_run : box22839_11_gram29_right.bind (run row22839Orientation.signs 0 0x0) = box22839_11_gram29_right :=
  run_from_zero row22839Orientation.signs 0 box22839_11_gram29_right

private def box22839_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram29_right 0 0 0 5 (199159100897893) false).map Grid.toRows)
private def box22839_11_gram35_left : Option (Grid 12) := box22839_11_gram35_leftRows.map Grid.ofRows
private theorem box22839_11_gram35_left_eq : splitChild? row22839Orientation.signs box22839_11_gram29_right 0 0 0 5 (199159100897893) false = box22839_11_gram35_left := by decide +kernel

private def box22839_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram29_right 0 0 0 5 (199159100897893) true).map Grid.toRows)
private def box22839_11_gram35_right : Option (Grid 12) := box22839_11_gram35_rightRows.map Grid.ofRows
private theorem box22839_11_gram35_right_eq : splitChild? row22839Orientation.signs box22839_11_gram29_right 0 0 0 5 (199159100897893) true = box22839_11_gram35_right := by decide +kernel

private def box22839_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram35_left.bind (run row22839Orientation.signs 23 0x6490a587605265408053605265407532803285718271649032107154a04360527351435140518531215065405310))).map Grid.toRows)
private def box22839_11_gram36_run0 : Option (Grid 12) := box22839_11_gram36_run0Rows.map Grid.ofRows
private theorem box22839_11_gram36_run0_eq : (box22839_11_gram35_left.bind (run row22839Orientation.signs 23 0x6490a587605265408053605265407532803285718271649032107154a04360527351435140518531215065405310)) = box22839_11_gram36_run0 := by decide +kernel

private theorem box22839_11_gram36_run : box22839_11_gram35_left.bind (run row22839Orientation.signs 23 0x6490a587605265408053605265407532803285718271649032107154a04360527351435140518531215065405310) = box22839_11_gram36_run0 :=
  box22839_11_gram36_run0_eq

private def box22839_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram36_run0 0 0 4 5 (110453648442542) false).map Grid.toRows)
private def box22839_11_gram36_left : Option (Grid 12) := box22839_11_gram36_leftRows.map Grid.ofRows
private theorem box22839_11_gram36_left_eq : splitChild? row22839Orientation.signs box22839_11_gram36_run0 0 0 4 5 (110453648442542) false = box22839_11_gram36_left := by decide +kernel

private def box22839_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram36_run0 0 0 4 5 (110453648442542) true).map Grid.toRows)
private def box22839_11_gram36_right : Option (Grid 12) := box22839_11_gram36_rightRows.map Grid.ofRows
private theorem box22839_11_gram36_right_eq : splitChild? row22839Orientation.signs box22839_11_gram36_run0 0 0 4 5 (110453648442542) true = box22839_11_gram36_right := by decide +kernel

private def box22839_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram36_left.bind (run row22839Orientation.signs 19 0xa4b5b4a5a5b4b4a0b460b0a4b054a054b460a574a754b054b062b265a574a743435140516540))).map Grid.toRows)
private def box22839_11_gram37_run0 : Option (Grid 12) := box22839_11_gram37_run0Rows.map Grid.ofRows
private theorem box22839_11_gram37_run0_eq : (box22839_11_gram36_left.bind (run row22839Orientation.signs 19 0xa4b5b4a5a5b4b4a0b460b0a4b054a054b460a574a754b054b062b265a574a743435140516540)) = box22839_11_gram37_run0 := by decide +kernel

private theorem box22839_11_gram37_run : box22839_11_gram36_left.bind (run row22839Orientation.signs 19 0xa4b5b4a5a5b4b4a0b460b0a4b054a054b460a574a754b054b062b265a574a743435140516540) = box22839_11_gram37_run0 :=
  box22839_11_gram37_run0_eq

def box22839_11_gram37 : Tree 12 := .close 19 0xa4b5b4a5a5b4b4a0b460b0a4b054a054b460a574a754b054b062b265a574a743435140516540
private theorem box22839_11_gram37_checked : box22839_11_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram37_run (by decide +kernel)

private def box22839_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram36_right.bind (run row22839Orientation.signs 32 0x5483854184bab8a48574b8548541b4a0b46084bab895b054a054b960b460a574b054b062b460a587b9a6b265a7849853b06260529540654084308475b265435140516540))).map Grid.toRows)
private def box22839_11_gram38_run0 : Option (Grid 12) := box22839_11_gram38_run0Rows.map Grid.ofRows
private theorem box22839_11_gram38_run0_eq : (box22839_11_gram36_right.bind (run row22839Orientation.signs 32 0x5483854184bab8a48574b8548541b4a0b46084bab895b054a054b960b460a574b054b062b460a587b9a6b265a7849853b06260529540654084308475b265435140516540)) = box22839_11_gram38_run0 := by decide +kernel

private def box22839_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram38_run0.bind (run row22839Orientation.signs 2 0x54838541))).map Grid.toRows)
private def box22839_11_gram38_run32 : Option (Grid 12) := box22839_11_gram38_run32Rows.map Grid.ofRows
private theorem box22839_11_gram38_run32_eq : (box22839_11_gram38_run0.bind (run row22839Orientation.signs 2 0x54838541)) = box22839_11_gram38_run32 := by decide +kernel

private theorem box22839_11_gram38_run : box22839_11_gram36_right.bind (run row22839Orientation.signs 34 0x5483854184bab8a48574b8548541b4a0b46084bab895b054a054b960b460a574b054b062b460a587b9a6b265a7849853b06260529540654084308475b265435140516540) = box22839_11_gram38_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0x5483854184bab8a48574b8548541b4a0b46084bab895b054a054b960b460a574b054b062b460a587b9a6b265a7849853b06260529540654084308475b265435140516540 box22839_11_gram38_run0_eq (box22839_11_gram38_run32_eq)

def box22839_11_gram38 : Tree 12 := .close 34 0x5483854184bab8a48574b8548541b4a0b46084bab895b054a054b960b460a574b054b062b460a587b9a6b265a7849853b06260529540654084308475b265435140516540
private theorem box22839_11_gram38_checked : box22839_11_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram38_run (by decide +kernel)

def box22839_11_gram36 : Tree 12 := .split 23 0x6490a587605265408053605265407532803285718271649032107154a04360527351435140518531215065405310 4 5 (110453648442542) box22839_11_gram37 box22839_11_gram38
private theorem box22839_11_gram36_checked : box22839_11_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram36_run box22839_11_gram36_left_eq box22839_11_gram36_right_eq box22839_11_gram37_checked box22839_11_gram38_checked

private def box22839_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram35_right.bind (run row22839Orientation.signs 2 0x40515310))).map Grid.toRows)
private def box22839_11_gram39_run0 : Option (Grid 12) := box22839_11_gram39_run0Rows.map Grid.ofRows
private theorem box22839_11_gram39_run0_eq : (box22839_11_gram35_right.bind (run row22839Orientation.signs 2 0x40515310)) = box22839_11_gram39_run0 := by decide +kernel

private theorem box22839_11_gram39_run : box22839_11_gram35_right.bind (run row22839Orientation.signs 2 0x40515310) = box22839_11_gram39_run0 :=
  box22839_11_gram39_run0_eq

private def box22839_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram39_run0 0 0 4 5 (110453648442542) false).map Grid.toRows)
private def box22839_11_gram39_left : Option (Grid 12) := box22839_11_gram39_leftRows.map Grid.ofRows
private theorem box22839_11_gram39_left_eq : splitChild? row22839Orientation.signs box22839_11_gram39_run0 0 0 4 5 (110453648442542) false = box22839_11_gram39_left := by decide +kernel

private def box22839_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram39_run0 0 0 4 5 (110453648442542) true).map Grid.toRows)
private def box22839_11_gram39_right : Option (Grid 12) := box22839_11_gram39_rightRows.map Grid.ofRows
private theorem box22839_11_gram39_right_eq : splitChild? row22839Orientation.signs box22839_11_gram39_run0 0 0 4 5 (110453648442542) true = box22839_11_gram39_right := by decide +kernel

private def box22839_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram39_left.bind (run row22839Orientation.signs 9 0xb495a274a3544253a7439543a24343514250))).map Grid.toRows)
private def box22839_11_gram40_run0 : Option (Grid 12) := box22839_11_gram40_run0Rows.map Grid.ofRows
private theorem box22839_11_gram40_run0_eq : (box22839_11_gram39_left.bind (run row22839Orientation.signs 9 0xb495a274a3544253a7439543a24343514250)) = box22839_11_gram40_run0 := by decide +kernel

private theorem box22839_11_gram40_run : box22839_11_gram39_left.bind (run row22839Orientation.signs 9 0xb495a274a3544253a7439543a24343514250) = box22839_11_gram40_run0 :=
  box22839_11_gram40_run0_eq

private def box22839_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram40_run0 0 0 0 5 (203690107459800) false).map Grid.toRows)
private def box22839_11_gram40_left : Option (Grid 12) := box22839_11_gram40_leftRows.map Grid.ofRows
private theorem box22839_11_gram40_left_eq : splitChild? row22839Orientation.signs box22839_11_gram40_run0 0 0 0 5 (203690107459800) false = box22839_11_gram40_left := by decide +kernel

private def box22839_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_11_gram40_run0 0 0 0 5 (203690107459800) true).map Grid.toRows)
private def box22839_11_gram40_right : Option (Grid 12) := box22839_11_gram40_rightRows.map Grid.ofRows
private theorem box22839_11_gram40_right_eq : splitChild? row22839Orientation.signs box22839_11_gram40_run0 0 0 0 5 (203690107459800) true = box22839_11_gram40_right := by decide +kernel

private def box22839_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram40_left.bind (run row22839Orientation.signs 32 0x54838543435185ba84ba54baa5b9a5b6a6b5b895a974a574a75497549853b960b460a5b6b9a6a6b5a674a574b054a743b0436052764285327532827164904250954065403210b495b3547354954390436052a532753273514351405185313250215065405310))).map Grid.toRows)
private def box22839_11_gram41_run0 : Option (Grid 12) := box22839_11_gram41_run0Rows.map Grid.ofRows
private theorem box22839_11_gram41_run0_eq : (box22839_11_gram40_left.bind (run row22839Orientation.signs 32 0x54838543435185ba84ba54baa5b9a5b6a6b5b895a974a574a75497549853b960b460a5b6b9a6a6b5a674a574b054a743b0436052764285327532827164904250954065403210b495b3547354954390436052a532753273514351405185313250215065405310)) = box22839_11_gram41_run0 := by decide +kernel

private def box22839_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram41_run0.bind (run row22839Orientation.signs 19 0x54838543435185ba84ba54baa5b9a5b6a6b5b895a974a574a75497549853b960b460a5b6b9a6))).map Grid.toRows)
private def box22839_11_gram41_run32 : Option (Grid 12) := box22839_11_gram41_run32Rows.map Grid.ofRows
private theorem box22839_11_gram41_run32_eq : (box22839_11_gram41_run0.bind (run row22839Orientation.signs 19 0x54838543435185ba84ba54baa5b9a5b6a6b5b895a974a574a75497549853b960b460a5b6b9a6)) = box22839_11_gram41_run32 := by decide +kernel

private theorem box22839_11_gram41_run : box22839_11_gram40_left.bind (run row22839Orientation.signs 51 0x54838543435185ba84ba54baa5b9a5b6a6b5b895a974a574a75497549853b960b460a5b6b9a6a6b5a674a574b054a743b0436052764285327532827164904250954065403210b495b3547354954390436052a532753273514351405185313250215065405310) = box22839_11_gram41_run32 :=
  run_from_eq row22839Orientation.signs 32 19 0x54838543435185ba84ba54baa5b9a5b6a6b5b895a974a574a75497549853b960b460a5b6b9a6a6b5a674a574b054a743b0436052764285327532827164904250954065403210b495b3547354954390436052a532753273514351405185313250215065405310 box22839_11_gram41_run0_eq (box22839_11_gram41_run32_eq)

def box22839_11_gram41 : Tree 12 := .close 51 0x54838543435185ba84ba54baa5b9a5b6a6b5b895a974a574a75497549853b960b460a5b6b9a6a6b5a674a574b054a743b0436052764285327532827164904250954065403210b495b3547354954390436052a532753273514351405185313250215065405310
private theorem box22839_11_gram41_checked : box22839_11_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box22839_11_gram41_run (by decide +kernel)

private def box22839_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram40_right.bind (run row22839Orientation.signs 32 0x824384328271435184ba54baa5b6a6b5b895a674a574a75471549853b960b460a5b6a6b5b095a674a574b054a743b04376428532753282716490425065403210b9a6b495b3547354954390436052a5327532435140513250215065405310))).map Grid.toRows)
private def box22839_11_gram42_run0 : Option (Grid 12) := box22839_11_gram42_run0Rows.map Grid.ofRows
private theorem box22839_11_gram42_run0_eq : (box22839_11_gram40_right.bind (run row22839Orientation.signs 32 0x824384328271435184ba54baa5b6a6b5b895a674a574a75471549853b960b460a5b6a6b5b095a674a574b054a743b04376428532753282716490425065403210b9a6b495b3547354954390436052a5327532435140513250215065405310)) = box22839_11_gram42_run0 := by decide +kernel

private def box22839_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram42_run0.bind (run row22839Orientation.signs 15 0x824384328271435184ba54baa5b6a6b5b895a674a574a75471549853b960))).map Grid.toRows)
private def box22839_11_gram42_run32 : Option (Grid 12) := box22839_11_gram42_run32Rows.map Grid.ofRows
private theorem box22839_11_gram42_run32_eq : (box22839_11_gram42_run0.bind (run row22839Orientation.signs 15 0x824384328271435184ba54baa5b6a6b5b895a674a574a75471549853b960)) = box22839_11_gram42_run32 := by decide +kernel

private theorem box22839_11_gram42_run : box22839_11_gram40_right.bind (run row22839Orientation.signs 47 0x824384328271435184ba54baa5b6a6b5b895a674a574a75471549853b960b460a5b6a6b5b095a674a574b054a743b04376428532753282716490425065403210b9a6b495b3547354954390436052a5327532435140513250215065405310) = box22839_11_gram42_run32 :=
  run_from_eq row22839Orientation.signs 32 15 0x824384328271435184ba54baa5b6a6b5b895a674a574a75471549853b960b460a5b6a6b5b095a674a574b054a743b04376428532753282716490425065403210b9a6b495b3547354954390436052a5327532435140513250215065405310 box22839_11_gram42_run0_eq (box22839_11_gram42_run32_eq)

def box22839_11_gram42 : Tree 12 := .close 47 0x824384328271435184ba54baa5b6a6b5b895a674a574a75471549853b960b460a5b6a6b5b095a674a574b054a743b04376428532753282716490425065403210b9a6b495b3547354954390436052a5327532435140513250215065405310
private theorem box22839_11_gram42_checked : box22839_11_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram42_run (by decide +kernel)

def box22839_11_gram40 : Tree 12 := .split 9 0xb495a274a3544253a7439543a24343514250 0 5 (203690107459800) box22839_11_gram41 box22839_11_gram42
private theorem box22839_11_gram40_checked : box22839_11_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box22839_11_gram40_run box22839_11_gram40_left_eq box22839_11_gram40_right_eq box22839_11_gram41_checked box22839_11_gram42_checked

private def box22839_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram39_right.bind (run row22839Orientation.signs 32 0x5483854384bab89585748541b960b46084bab8958574b054b960b46084bab895b095b054b960b460b095b054b043b9a6b495b3549853857195419540b4957154954391439043435140519540))).map Grid.toRows)
private def box22839_11_gram43_run0 : Option (Grid 12) := box22839_11_gram43_run0Rows.map Grid.ofRows
private theorem box22839_11_gram43_run0_eq : (box22839_11_gram39_right.bind (run row22839Orientation.signs 32 0x5483854384bab89585748541b960b46084bab8958574b054b960b46084bab895b095b054b960b460b095b054b043b9a6b495b3549853857195419540b4957154954391439043435140519540)) = box22839_11_gram43_run0 := by decide +kernel

private def box22839_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_11_gram43_run0.bind (run row22839Orientation.signs 6 0x5483854384bab89585748541))).map Grid.toRows)
private def box22839_11_gram43_run32 : Option (Grid 12) := box22839_11_gram43_run32Rows.map Grid.ofRows
private theorem box22839_11_gram43_run32_eq : (box22839_11_gram43_run0.bind (run row22839Orientation.signs 6 0x5483854384bab89585748541)) = box22839_11_gram43_run32 := by decide +kernel

private theorem box22839_11_gram43_run : box22839_11_gram39_right.bind (run row22839Orientation.signs 38 0x5483854384bab89585748541b960b46084bab8958574b054b960b46084bab895b095b054b960b460b095b054b043b9a6b495b3549853857195419540b4957154954391439043435140519540) = box22839_11_gram43_run32 :=
  run_from_eq row22839Orientation.signs 32 6 0x5483854384bab89585748541b960b46084bab8958574b054b960b46084bab895b095b054b960b460b095b054b043b9a6b495b3549853857195419540b4957154954391439043435140519540 box22839_11_gram43_run0_eq (box22839_11_gram43_run32_eq)

def box22839_11_gram43 : Tree 12 := .close 38 0x5483854384bab89585748541b960b46084bab8958574b054b960b46084bab895b095b054b960b460b095b054b043b9a6b495b3549853857195419540b4957154954391439043435140519540
private theorem box22839_11_gram43_checked : box22839_11_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box22839_11_gram43_run (by decide +kernel)

def box22839_11_gram39 : Tree 12 := .split 2 0x40515310 4 5 (110453648442542) box22839_11_gram40 box22839_11_gram43
private theorem box22839_11_gram39_checked : box22839_11_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram39_run box22839_11_gram39_left_eq box22839_11_gram39_right_eq box22839_11_gram40_checked box22839_11_gram43_checked

def box22839_11_gram35 : Tree 12 := .split 0 0x0 0 5 (199159100897893) box22839_11_gram36 box22839_11_gram39
private theorem box22839_11_gram35_checked : box22839_11_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram35_run box22839_11_gram35_left_eq box22839_11_gram35_right_eq box22839_11_gram36_checked box22839_11_gram39_checked

def box22839_11_gram29 : Tree 12 := .split 4 0xa587753264904051 4 5 (105065011141223) box22839_11_gram30 box22839_11_gram35
private theorem box22839_11_gram29_checked : box22839_11_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram29_run box22839_11_gram29_left_eq box22839_11_gram29_right_eq box22839_11_gram30_checked box22839_11_gram35_checked

def box22839_11_gram23 : Tree 12 := .split 0 0x0 0 5 (190097087774079) box22839_11_gram24 box22839_11_gram29
private theorem box22839_11_gram23_checked : box22839_11_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram23_run box22839_11_gram23_left_eq box22839_11_gram23_right_eq box22839_11_gram24_checked box22839_11_gram29_checked

def box22839_11_gram13 : Tree 12 := .split 0 0x0 4 5 (94287736538586) box22839_11_gram14 box22839_11_gram23
theorem box22839_11_gram13_checked : box22839_11_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box22839_11_gram13_run box22839_11_gram13_left_eq box22839_11_gram13_right_eq box22839_11_gram14_checked box22839_11_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
