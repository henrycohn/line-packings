module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram873_right.bind (run row27686Orientation.signs 2 0x75a1a341))).map Grid.toRows)
private def box27686_14_gram887_run0 : Option (Grid 12) := box27686_14_gram887_run0Rows.map Grid.ofRows
private theorem box27686_14_gram887_run0_eq : (box27686_14_gram873_right.bind (run row27686Orientation.signs 2 0x75a1a341)) = box27686_14_gram887_run0 := by decide +kernel

private theorem box27686_14_gram887_run : box27686_14_gram873_right.bind (run row27686Orientation.signs 2 0x75a1a341) = box27686_14_gram887_run0 :=
  box27686_14_gram887_run0_eq

private def box27686_14_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram887_run0 0 0 3 7 (27071641644031) false).map Grid.toRows)
private def box27686_14_gram887_left : Option (Grid 12) := box27686_14_gram887_leftRows.map Grid.ofRows
private theorem box27686_14_gram887_left_eq : splitChild? row27686Orientation.signs box27686_14_gram887_run0 0 0 3 7 (27071641644031) false = box27686_14_gram887_left := by decide +kernel

private def box27686_14_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram887_run0 0 0 3 7 (27071641644031) true).map Grid.toRows)
private def box27686_14_gram887_right : Option (Grid 12) := box27686_14_gram887_rightRows.map Grid.ofRows
private theorem box27686_14_gram887_right_eq : splitChild? row27686Orientation.signs box27686_14_gram887_run0 0 0 3 7 (27071641644031) true = box27686_14_gram887_right := by decide +kernel

private def box27686_14_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram887_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_14_gram888_run0 : Option (Grid 12) := box27686_14_gram888_run0Rows.map Grid.ofRows
private theorem box27686_14_gram888_run0_eq : (box27686_14_gram887_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_14_gram888_run0 := by decide +kernel

private theorem box27686_14_gram888_run : box27686_14_gram887_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_14_gram888_run0 :=
  box27686_14_gram888_run0_eq

private def box27686_14_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram888_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram888_left : Option (Grid 12) := box27686_14_gram888_leftRows.map Grid.ofRows
private theorem box27686_14_gram888_left_eq : splitChild? row27686Orientation.signs box27686_14_gram888_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram888_left := by decide +kernel

private def box27686_14_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram888_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram888_right : Option (Grid 12) := box27686_14_gram888_rightRows.map Grid.ofRows
private theorem box27686_14_gram888_right_eq : splitChild? row27686Orientation.signs box27686_14_gram888_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram888_right := by decide +kernel

private def box27686_14_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram888_left.bind (run row27686Orientation.signs 20 0x8493984084a787a38493217350736372a3419731503140313270981080739143a471537143717031))).map Grid.toRows)
private def box27686_14_gram889_run0 : Option (Grid 12) := box27686_14_gram889_run0Rows.map Grid.ofRows
private theorem box27686_14_gram889_run0_eq : (box27686_14_gram888_left.bind (run row27686Orientation.signs 20 0x8493984084a787a38493217350736372a3419731503140313270981080739143a471537143717031)) = box27686_14_gram889_run0 := by decide +kernel

private theorem box27686_14_gram889_run : box27686_14_gram888_left.bind (run row27686Orientation.signs 20 0x8493984084a787a38493217350736372a3419731503140313270981080739143a471537143717031) = box27686_14_gram889_run0 :=
  box27686_14_gram889_run0_eq

private def box27686_14_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram889_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram889_left : Option (Grid 12) := box27686_14_gram889_leftRows.map Grid.ofRows
private theorem box27686_14_gram889_left_eq : splitChild? row27686Orientation.signs box27686_14_gram889_run0 0 0 1 10 (148617386513093) false = box27686_14_gram889_left := by decide +kernel

private def box27686_14_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram889_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram889_right : Option (Grid 12) := box27686_14_gram889_rightRows.map Grid.ofRows
private theorem box27686_14_gram889_right_eq : splitChild? row27686Orientation.signs box27686_14_gram889_run0 0 0 1 10 (148617386513093) true = box27686_14_gram889_right := by decide +kernel

private def box27686_14_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram889_left.bind (run row27686Orientation.signs 32 0x1083807380728162826186b996b898b661a59671a6218621762161a582738173769296718741a62161a581738741a62161a5a62161a598737692a62192a0974061528471a0515031914097a387a392a390a38493a983a27352735371a341a940984084a787a380a3a07375a1a471a371a341))).map Grid.toRows)
private def box27686_14_gram890_run0 : Option (Grid 12) := box27686_14_gram890_run0Rows.map Grid.ofRows
private theorem box27686_14_gram890_run0_eq : (box27686_14_gram889_left.bind (run row27686Orientation.signs 32 0x1083807380728162826186b996b898b661a59671a6218621762161a582738173769296718741a62161a581738741a62161a5a62161a598737692a62192a0974061528471a0515031914097a387a392a390a38493a983a27352735371a341a940984084a787a380a3a07375a1a471a371a341)) = box27686_14_gram890_run0 := by decide +kernel

private def box27686_14_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram890_run0.bind (run row27686Orientation.signs 25 0x1083807380728162826186b996b898b661a59671a6218621762161a582738173769296718741a62161a581738741a62161a5))).map Grid.toRows)
private def box27686_14_gram890_run32 : Option (Grid 12) := box27686_14_gram890_run32Rows.map Grid.ofRows
private theorem box27686_14_gram890_run32_eq : (box27686_14_gram890_run0.bind (run row27686Orientation.signs 25 0x1083807380728162826186b996b898b661a59671a6218621762161a582738173769296718741a62161a581738741a62161a5)) = box27686_14_gram890_run32 := by decide +kernel

private theorem box27686_14_gram890_run : box27686_14_gram889_left.bind (run row27686Orientation.signs 57 0x1083807380728162826186b996b898b661a59671a6218621762161a582738173769296718741a62161a581738741a62161a5a62161a598737692a62192a0974061528471a0515031914097a387a392a390a38493a983a27352735371a341a940984084a787a380a3a07375a1a471a371a341) = box27686_14_gram890_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x1083807380728162826186b996b898b661a59671a6218621762161a582738173769296718741a62161a581738741a62161a5a62161a598737692a62192a0974061528471a0515031914097a387a392a390a38493a983a27352735371a341a940984084a787a380a3a07375a1a471a371a341 box27686_14_gram890_run0_eq (box27686_14_gram890_run32_eq)

def box27686_14_gram890 : Tree 12 := .close 57 0x1083807380728162826186b996b898b661a59671a6218621762161a582738173769296718741a62161a581738741a62161a5a62161a598737692a62192a0974061528471a0515031914097a387a392a390a38493a983a27352735371a341a940984084a787a380a3a07375a1a471a371a341
private theorem box27686_14_gram890_checked : box27686_14_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram889_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram890_run (by decide +kernel)

private def box27686_14_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram889_right.bind (run row27686Orientation.signs 32 0x63b8b39898b698739671862176216321974086b996b861a590a3987321739671a6218621762132a0a94061a5a2738273217376a2a62132a098409740914061a587a3a273a0738073a653635284715371a34184a7a675527387a175a182a1a471a051))).map Grid.toRows)
private def box27686_14_gram891_run0 : Option (Grid 12) := box27686_14_gram891_run0Rows.map Grid.ofRows
private theorem box27686_14_gram891_run0_eq : (box27686_14_gram889_right.bind (run row27686Orientation.signs 32 0x63b8b39898b698739671862176216321974086b996b861a590a3987321739671a6218621762132a0a94061a5a2738273217376a2a62132a098409740914061a587a3a273a0738073a653635284715371a34184a7a675527387a175a182a1a471a051)) = box27686_14_gram891_run0 := by decide +kernel

private def box27686_14_gram891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram891_run0.bind (run row27686Orientation.signs 17 0x63b8b39898b698739671862176216321974086b996b861a590a3987321739671a621))).map Grid.toRows)
private def box27686_14_gram891_run32 : Option (Grid 12) := box27686_14_gram891_run32Rows.map Grid.ofRows
private theorem box27686_14_gram891_run32_eq : (box27686_14_gram891_run0.bind (run row27686Orientation.signs 17 0x63b8b39898b698739671862176216321974086b996b861a590a3987321739671a621)) = box27686_14_gram891_run32 := by decide +kernel

private theorem box27686_14_gram891_run : box27686_14_gram889_right.bind (run row27686Orientation.signs 49 0x63b8b39898b698739671862176216321974086b996b861a590a3987321739671a6218621762132a0a94061a5a2738273217376a2a62132a098409740914061a587a3a273a0738073a653635284715371a34184a7a675527387a175a182a1a471a051) = box27686_14_gram891_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b8b39898b698739671862176216321974086b996b861a590a3987321739671a6218621762132a0a94061a5a2738273217376a2a62132a098409740914061a587a3a273a0738073a653635284715371a34184a7a675527387a175a182a1a471a051 box27686_14_gram891_run0_eq (box27686_14_gram891_run32_eq)

def box27686_14_gram891 : Tree 12 := .close 49 0x63b8b39898b698739671862176216321974086b996b861a590a3987321739671a6218621762132a0a94061a5a2738273217376a2a62132a098409740914061a587a3a273a0738073a653635284715371a34184a7a675527387a175a182a1a471a051
private theorem box27686_14_gram891_checked : box27686_14_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram889_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram891_run (by decide +kernel)

def box27686_14_gram889 : Tree 12 := .split 20 0x8493984084a787a38493217350736372a3419731503140313270981080739143a471537143717031 1 10 (148617386513093) box27686_14_gram890 box27686_14_gram891
private theorem box27686_14_gram889_checked : box27686_14_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram888_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram889_run box27686_14_gram889_left_eq box27686_14_gram889_right_eq box27686_14_gram890_checked box27686_14_gram891_checked

private def box27686_14_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram888_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a52173a621321061a5a273217384935041a6219840321061a5849321738073a65363525471973198409140321084a787a375a3a2735273217380736372a341503140313270914387a175a1a471537143717031))).map Grid.toRows)
private def box27686_14_gram892_run0 : Option (Grid 12) := box27686_14_gram892_run0Rows.map Grid.ofRows
private theorem box27686_14_gram892_run0_eq : (box27686_14_gram888_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a52173a621321061a5a273217384935041a6219840321061a5849321738073a65363525471973198409140321084a787a375a3a2735273217380736372a341503140313270914387a175a1a471537143717031)) = box27686_14_gram892_run0 := by decide +kernel

private def box27686_14_gram892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram892_run0.bind (run row27686Orientation.signs 15 0x61a5a2732173a621321061a52173a621321061a5a273217384935041a621))).map Grid.toRows)
private def box27686_14_gram892_run32 : Option (Grid 12) := box27686_14_gram892_run32Rows.map Grid.ofRows
private theorem box27686_14_gram892_run32_eq : (box27686_14_gram892_run0.bind (run row27686Orientation.signs 15 0x61a5a2732173a621321061a52173a621321061a5a273217384935041a621)) = box27686_14_gram892_run32 := by decide +kernel

private theorem box27686_14_gram892_run : box27686_14_gram888_right.bind (run row27686Orientation.signs 47 0x61a5a2732173a621321061a52173a621321061a5a273217384935041a6219840321061a5849321738073a65363525471973198409140321084a787a375a3a2735273217380736372a341503140313270914387a175a1a471537143717031) = box27686_14_gram892_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61a5a2732173a621321061a52173a621321061a5a273217384935041a6219840321061a5849321738073a65363525471973198409140321084a787a375a3a2735273217380736372a341503140313270914387a175a1a471537143717031 box27686_14_gram892_run0_eq (box27686_14_gram892_run32_eq)

private def box27686_14_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram892_run32 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram892_left : Option (Grid 12) := box27686_14_gram892_leftRows.map Grid.ofRows
private theorem box27686_14_gram892_left_eq : splitChild? row27686Orientation.signs box27686_14_gram892_run32 0 0 1 10 (148617386513093) false = box27686_14_gram892_left := by decide +kernel

private def box27686_14_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram892_run32 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram892_right : Option (Grid 12) := box27686_14_gram892_rightRows.map Grid.ofRows
private theorem box27686_14_gram892_right_eq : splitChild? row27686Orientation.signs box27686_14_gram892_run32 0 0 1 10 (148617386513093) true = box27686_14_gram892_right := by decide +kernel

private def box27686_14_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram892_left.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b661a596719741a6218621762198409740914086b998b661a590a38493a983a27382732173967184718261a05197415031a6218621762132a098409740914086b961a587a390a38493a983a27382732173807382a1967184715371a0519741a341a621762132a0a940984084a761a587a3a2732173a0738073507376a287a175a1a471a371a051a341a6213210))).map Grid.toRows)
private def box27686_14_gram893_run0 : Option (Grid 12) := box27686_14_gram893_run0Rows.map Grid.ofRows
private theorem box27686_14_gram893_run0_eq : (box27686_14_gram892_left.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b661a596719741a6218621762198409740914086b998b661a590a38493a983a27382732173967184718261a05197415031a6218621762132a098409740914086b961a587a390a38493a983a27382732173807382a1967184715371a0519741a341a621762132a0a940984084a761a587a3a2732173a0738073507376a287a175a1a471a371a051a341a6213210)) = box27686_14_gram893_run0 := by decide +kernel

private def box27686_14_gram893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram893_run0.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b661a596719741a6218621762198409740914086b998b661a590a38493a983a27382732173967184718261a05197415031a6218621762132a098409740914086b961a587a390a38493a983a273))).map Grid.toRows)
private def box27686_14_gram893_run32 : Option (Grid 12) := box27686_14_gram893_run32Rows.map Grid.ofRows
private theorem box27686_14_gram893_run32_eq : (box27686_14_gram893_run0.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b661a596719741a6218621762198409740914086b998b661a590a38493a983a27382732173967184718261a05197415031a6218621762132a098409740914086b961a587a390a38493a983a273)) = box27686_14_gram893_run32 := by decide +kernel

private def box27686_14_gram893_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram893_run32.bind (run row27686Orientation.signs 12 0x86919681986186b996b898b661a596719741a62186217621))).map Grid.toRows)
private def box27686_14_gram893_run64 : Option (Grid 12) := box27686_14_gram893_run64Rows.map Grid.ofRows
private theorem box27686_14_gram893_run64_eq : (box27686_14_gram893_run32.bind (run row27686Orientation.signs 12 0x86919681986186b996b898b661a596719741a62186217621)) = box27686_14_gram893_run64 := by decide +kernel

private theorem box27686_14_gram893_run : box27686_14_gram892_left.bind (run row27686Orientation.signs 76 0x86919681986186b996b898b661a596719741a6218621762198409740914086b998b661a590a38493a983a27382732173967184718261a05197415031a6218621762132a098409740914086b961a587a390a38493a983a27382732173807382a1967184715371a0519741a341a621762132a0a940984084a761a587a3a2732173a0738073507376a287a175a1a471a371a051a341a6213210) = box27686_14_gram893_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x86919681986186b996b898b661a596719741a6218621762198409740914086b998b661a590a38493a983a27382732173967184718261a05197415031a6218621762132a098409740914086b961a587a390a38493a983a27382732173807382a1967184715371a0519741a341a621762132a0a940984084a761a587a3a2732173a0738073507376a287a175a1a471a371a051a341a6213210 box27686_14_gram893_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x86919681986186b996b898b661a596719741a6218621762198409740914086b998b661a590a38493a983a27382732173967184718261a05197415031a6218621762132a098409740914086b961a587a390a38493a983a273 box27686_14_gram893_run32_eq (box27686_14_gram893_run64_eq))

def box27686_14_gram893 : Tree 12 := .close 76 0x86919681986186b996b898b661a596719741a6218621762198409740914086b998b661a590a38493a983a27382732173967184718261a05197415031a6218621762132a098409740914086b961a587a390a38493a983a27382732173807382a1967184715371a0519741a341a621762132a0a940984084a761a587a3a2732173a0738073507376a287a175a1a471a371a051a341a6213210
private theorem box27686_14_gram893_checked : box27686_14_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram892_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram893_run (by decide +kernel)

private def box27686_14_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram892_right.bind (run row27686Orientation.signs 32 0x64a0a6906490a94060a996b898b690a3605296716471a0515031a62186217621a94098409740914086b961a590a384938273527321738073914382a19671847153716451a0519741a3414031a621762132a0a940984084a743a761a5a67587a3a273a0738073507376a287a175a1a471a051a341a621))).map Grid.toRows)
private def box27686_14_gram894_run0 : Option (Grid 12) := box27686_14_gram894_run0Rows.map Grid.ofRows
private theorem box27686_14_gram894_run0_eq : (box27686_14_gram892_right.bind (run row27686Orientation.signs 32 0x64a0a6906490a94060a996b898b690a3605296716471a0515031a62186217621a94098409740914086b961a590a384938273527321738073914382a19671847153716451a0519741a3414031a621762132a0a940984084a743a761a5a67587a3a273a0738073507376a287a175a1a471a051a341a621)) = box27686_14_gram894_run0 := by decide +kernel

private def box27686_14_gram894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram894_run0.bind (run row27686Orientation.signs 27 0x64a0a6906490a94060a996b898b690a3605296716471a0515031a62186217621a94098409740914086b961a590a38493827352732173))).map Grid.toRows)
private def box27686_14_gram894_run32 : Option (Grid 12) := box27686_14_gram894_run32Rows.map Grid.ofRows
private theorem box27686_14_gram894_run32_eq : (box27686_14_gram894_run0.bind (run row27686Orientation.signs 27 0x64a0a6906490a94060a996b898b690a3605296716471a0515031a62186217621a94098409740914086b961a590a38493827352732173)) = box27686_14_gram894_run32 := by decide +kernel

private theorem box27686_14_gram894_run : box27686_14_gram892_right.bind (run row27686Orientation.signs 59 0x64a0a6906490a94060a996b898b690a3605296716471a0515031a62186217621a94098409740914086b961a590a384938273527321738073914382a19671847153716451a0519741a3414031a621762132a0a940984084a743a761a5a67587a3a273a0738073507376a287a175a1a471a051a341a621) = box27686_14_gram894_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x64a0a6906490a94060a996b898b690a3605296716471a0515031a62186217621a94098409740914086b961a590a384938273527321738073914382a19671847153716451a0519741a3414031a621762132a0a940984084a743a761a5a67587a3a273a0738073507376a287a175a1a471a051a341a621 box27686_14_gram894_run0_eq (box27686_14_gram894_run32_eq)

def box27686_14_gram894 : Tree 12 := .close 59 0x64a0a6906490a94060a996b898b690a3605296716471a0515031a62186217621a94098409740914086b961a590a384938273527321738073914382a19671847153716451a0519741a3414031a621762132a0a940984084a743a761a5a67587a3a273a0738073507376a287a175a1a471a051a341a621
private theorem box27686_14_gram894_checked : box27686_14_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram892_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram894_run (by decide +kernel)

def box27686_14_gram892 : Tree 12 := .split 47 0x61a5a2732173a621321061a52173a621321061a5a273217384935041a6219840321061a5849321738073a65363525471973198409140321084a787a375a3a2735273217380736372a341503140313270914387a175a1a471537143717031 1 10 (148617386513093) box27686_14_gram893 box27686_14_gram894
private theorem box27686_14_gram892_checked : box27686_14_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram888_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram892_run box27686_14_gram892_left_eq box27686_14_gram892_right_eq box27686_14_gram893_checked box27686_14_gram894_checked

def box27686_14_gram888 : Tree 12 := .split 1 0x87a3 1 7 (-79087867400196) box27686_14_gram889 box27686_14_gram892
private theorem box27686_14_gram888_checked : box27686_14_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram887_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram888_run box27686_14_gram888_left_eq box27686_14_gram888_right_eq box27686_14_gram889_checked box27686_14_gram892_checked

private def box27686_14_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram887_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_14_gram895_run0 : Option (Grid 12) := box27686_14_gram895_run0Rows.map Grid.ofRows
private theorem box27686_14_gram895_run0_eq : (box27686_14_gram887_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_14_gram895_run0 := by decide +kernel

private theorem box27686_14_gram895_run : box27686_14_gram887_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_14_gram895_run0 :=
  box27686_14_gram895_run0_eq

private def box27686_14_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram895_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram895_left : Option (Grid 12) := box27686_14_gram895_leftRows.map Grid.ofRows
private theorem box27686_14_gram895_left_eq : splitChild? row27686Orientation.signs box27686_14_gram895_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram895_left := by decide +kernel

private def box27686_14_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram895_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram895_right : Option (Grid 12) := box27686_14_gram895_rightRows.map Grid.ofRows
private theorem box27686_14_gram895_right_eq : splitChild? row27686Orientation.signs box27686_14_gram895_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram895_right := by decide +kernel

private def box27686_14_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram895_left.bind (run row27686Orientation.signs 24 0x98408073847184a787939840974084a787a38493217363725371a3419731403132709810807350739143a47143717031))).map Grid.toRows)
private def box27686_14_gram896_run0 : Option (Grid 12) := box27686_14_gram896_run0Rows.map Grid.ofRows
private theorem box27686_14_gram896_run0_eq : (box27686_14_gram895_left.bind (run row27686Orientation.signs 24 0x98408073847184a787939840974084a787a38493217363725371a3419731403132709810807350739143a47143717031)) = box27686_14_gram896_run0 := by decide +kernel

private theorem box27686_14_gram896_run : box27686_14_gram895_left.bind (run row27686Orientation.signs 24 0x98408073847184a787939840974084a787a38493217363725371a3419731403132709810807350739143a47143717031) = box27686_14_gram896_run0 :=
  box27686_14_gram896_run0_eq

private def box27686_14_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram896_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram896_left : Option (Grid 12) := box27686_14_gram896_leftRows.map Grid.ofRows
private theorem box27686_14_gram896_left_eq : splitChild? row27686Orientation.signs box27686_14_gram896_run0 0 0 1 10 (148617386513093) false = box27686_14_gram896_left := by decide +kernel

private def box27686_14_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram896_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram896_right : Option (Grid 12) := box27686_14_gram896_rightRows.map Grid.ofRows
private theorem box27686_14_gram896_right_eq : splitChild? row27686Orientation.signs box27686_14_gram896_run0 0 0 1 10 (148617386513093) true = box27686_14_gram896_right := by decide +kernel

private def box27686_14_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram896_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573ba92b792b3a9b265b573b79292a0a940b39890a39873a0515031a9409740b79497a387a392a390a3a9839873a27352735371a341a94087a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_14_gram897_run0 : Option (Grid 12) := box27686_14_gram897_run0Rows.map Grid.ofRows
private theorem box27686_14_gram897_run0_eq : (box27686_14_gram896_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573ba92b792b3a9b265b573b79292a0a940b39890a39873a0515031a9409740b79497a387a392a390a3a9839873a27352735371a341a94087a3a07375a1a471a371a051)) = box27686_14_gram897_run0 := by decide +kernel

private def box27686_14_gram897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram897_run0.bind (run row27686Orientation.signs 5 0xa15252b6b2a3b573ba92))).map Grid.toRows)
private def box27686_14_gram897_run32 : Option (Grid 12) := box27686_14_gram897_run32Rows.map Grid.ofRows
private theorem box27686_14_gram897_run32_eq : (box27686_14_gram897_run0.bind (run row27686Orientation.signs 5 0xa15252b6b2a3b573ba92)) = box27686_14_gram897_run32 := by decide +kernel

private theorem box27686_14_gram897_run : box27686_14_gram896_left.bind (run row27686Orientation.signs 37 0xa15252b6b2a3b573ba92b792b3a9b265b573b79292a0a940b39890a39873a0515031a9409740b79497a387a392a390a3a9839873a27352735371a341a94087a3a07375a1a471a371a051) = box27686_14_gram897_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa15252b6b2a3b573ba92b792b3a9b265b573b79292a0a940b39890a39873a0515031a9409740b79497a387a392a390a3a9839873a27352735371a341a94087a3a07375a1a471a371a051 box27686_14_gram897_run0_eq (box27686_14_gram897_run32_eq)

def box27686_14_gram897 : Tree 12 := .close 37 0xa15252b6b2a3b573ba92b792b3a9b265b573b79292a0a940b39890a39873a0515031a9409740b79497a387a392a390a3a9839873a27352735371a341a94087a3a07375a1a471a371a051
private theorem box27686_14_gram897_checked : box27686_14_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram896_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram897_run (by decide +kernel)

private def box27686_14_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram896_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698739671862176216321974086b961a582a390a39873827321739671a651a62132a0a9409740914061a590a3a2732173914376a2a05150314031a62132a0a94043a761a587a3a273a65363525371a34132a0a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_14_gram898_run0 : Option (Grid 12) := box27686_14_gram898_run0Rows.map Grid.ofRows
private theorem box27686_14_gram898_run0_eq : (box27686_14_gram896_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698739671862176216321974086b961a582a390a39873827321739671a651a62132a0a9409740914061a590a3a2732173914376a2a05150314031a62132a0a94043a761a587a3a273a65363525371a34132a0a2735273a07375a1a471a051a341)) = box27686_14_gram898_run0 := by decide +kernel

private def box27686_14_gram898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram898_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b698739671862176216321974086b961a582a390a39873827321739671a651a621))).map Grid.toRows)
private def box27686_14_gram898_run32 : Option (Grid 12) := box27686_14_gram898_run32Rows.map Grid.ofRows
private theorem box27686_14_gram898_run32_eq : (box27686_14_gram898_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b698739671862176216321974086b961a582a390a39873827321739671a651a621)) = box27686_14_gram898_run32 := by decide +kernel

private theorem box27686_14_gram898_run : box27686_14_gram896_right.bind (run row27686Orientation.signs 52 0x63b996b8b39898b698739671862176216321974086b961a582a390a39873827321739671a651a62132a0a9409740914061a590a3a2732173914376a2a05150314031a62132a0a94043a761a587a3a273a65363525371a34132a0a2735273a07375a1a471a051a341) = box27686_14_gram898_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b996b8b39898b698739671862176216321974086b961a582a390a39873827321739671a651a62132a0a9409740914061a590a3a2732173914376a2a05150314031a62132a0a94043a761a587a3a273a65363525371a34132a0a2735273a07375a1a471a051a341 box27686_14_gram898_run0_eq (box27686_14_gram898_run32_eq)

def box27686_14_gram898 : Tree 12 := .close 52 0x63b996b8b39898b698739671862176216321974086b961a582a390a39873827321739671a651a62132a0a9409740914061a590a3a2732173914376a2a05150314031a62132a0a94043a761a587a3a273a65363525371a34132a0a2735273a07375a1a471a051a341
private theorem box27686_14_gram898_checked : box27686_14_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram896_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram898_run (by decide +kernel)

def box27686_14_gram896 : Tree 12 := .split 24 0x98408073847184a787939840974084a787a38493217363725371a3419731403132709810807350739143a47143717031 1 10 (148617386513093) box27686_14_gram897 box27686_14_gram898
private theorem box27686_14_gram896_checked : box27686_14_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram895_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram896_run box27686_14_gram896_left_eq box27686_14_gram896_right_eq box27686_14_gram897_checked box27686_14_gram898_checked

private def box27686_14_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram895_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a576a2a62161a5a62161a58493a621984061a5849382738073a6536352984084a787a3a273527321738073507363725371a3419731503140313270914375a1a471537143717031))).map Grid.toRows)
private def box27686_14_gram899_run0 : Option (Grid 12) := box27686_14_gram899_run0Rows.map Grid.ofRows
private theorem box27686_14_gram899_run0_eq : (box27686_14_gram895_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a576a2a62161a5a62161a58493a621984061a5849382738073a6536352984084a787a3a273527321738073507363725371a3419731503140313270914375a1a471537143717031)) = box27686_14_gram899_run0 := by decide +kernel

private def box27686_14_gram899_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram899_run0.bind (run row27686Orientation.signs 8 0x61a5a62161a5a62161a576a2a62161a5))).map Grid.toRows)
private def box27686_14_gram899_run32 : Option (Grid 12) := box27686_14_gram899_run32Rows.map Grid.ofRows
private theorem box27686_14_gram899_run32_eq : (box27686_14_gram899_run0.bind (run row27686Orientation.signs 8 0x61a5a62161a5a62161a576a2a62161a5)) = box27686_14_gram899_run32 := by decide +kernel

private theorem box27686_14_gram899_run : box27686_14_gram895_right.bind (run row27686Orientation.signs 40 0x61a5a62161a5a62161a576a2a62161a5a62161a58493a621984061a5849382738073a6536352984084a787a3a273527321738073507363725371a3419731503140313270914375a1a471537143717031) = box27686_14_gram899_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a5a62161a5a62161a576a2a62161a5a62161a58493a621984061a5849382738073a6536352984084a787a3a273527321738073507363725371a3419731503140313270914375a1a471537143717031 box27686_14_gram899_run0_eq (box27686_14_gram899_run32_eq)

private def box27686_14_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram899_run32 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram899_left : Option (Grid 12) := box27686_14_gram899_leftRows.map Grid.ofRows
private theorem box27686_14_gram899_left_eq : splitChild? row27686Orientation.signs box27686_14_gram899_run32 0 0 1 10 (148617386513093) false = box27686_14_gram899_left := by decide +kernel

private def box27686_14_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram899_run32 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram899_right : Option (Grid 12) := box27686_14_gram899_rightRows.map Grid.ofRows
private theorem box27686_14_gram899_right_eq : splitChild? row27686Orientation.signs box27686_14_gram899_run32 0 0 1 10 (148617386513093) true = box27686_14_gram899_right := by decide +kernel

private def box27686_14_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram899_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219840974086b961a590a38493a983827321738073967184718261a6218621762132a0a94098409740914084a761a587a380a3a273a07387a182a1a471a371a051a341a621))).map Grid.toRows)
private def box27686_14_gram900_run0 : Option (Grid 12) := box27686_14_gram900_run0Rows.map Grid.ofRows
private theorem box27686_14_gram900_run0_eq : (box27686_14_gram899_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219840974086b961a590a38493a983827321738073967184718261a6218621762132a0a94098409740914084a761a587a380a3a273a07387a182a1a471a371a051a341a621)) = box27686_14_gram900_run0 := by decide +kernel

private def box27686_14_gram900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram900_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696718621762198409740))).map Grid.toRows)
private def box27686_14_gram900_run32 : Option (Grid 12) := box27686_14_gram900_run32Rows.map Grid.ofRows
private theorem box27686_14_gram900_run32_eq : (box27686_14_gram900_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696718621762198409740)) = box27686_14_gram900_run32 := by decide +kernel

private theorem box27686_14_gram900_run : box27686_14_gram899_left.bind (run row27686Orientation.signs 40 0x86b996b898b69671862176219840974086b961a590a38493a983827321738073967184718261a6218621762132a0a94098409740914084a761a587a380a3a273a07387a182a1a471a371a051a341a621) = box27686_14_gram900_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b69671862176219840974086b961a590a38493a983827321738073967184718261a6218621762132a0a94098409740914084a761a587a380a3a273a07387a182a1a471a371a051a341a621 box27686_14_gram900_run0_eq (box27686_14_gram900_run32_eq)

def box27686_14_gram900 : Tree 12 := .close 40 0x86b996b898b69671862176219840974086b961a590a38493a983827321738073967184718261a6218621762132a0a94098409740914084a761a587a380a3a273a07387a182a1a471a371a051a341a621
private theorem box27686_14_gram900_checked : box27686_14_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram899_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram900_run (by decide +kernel)

private def box27686_14_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram899_right.bind (run row27686Orientation.signs 32 0x96b898b69873967197318621762198409740914086b961a590a3849382732173914396718471a6514031a621762132a0a94098409740914084a743a761a5a67587a380a3a273a073807387a175a182a1a471a051a341))).map Grid.toRows)
private def box27686_14_gram901_run0 : Option (Grid 12) := box27686_14_gram901_run0Rows.map Grid.ofRows
private theorem box27686_14_gram901_run0_eq : (box27686_14_gram899_right.bind (run row27686Orientation.signs 32 0x96b898b69873967197318621762198409740914086b961a590a3849382732173914396718471a6514031a621762132a0a94098409740914084a743a761a5a67587a380a3a273a073807387a175a182a1a471a051a341)) = box27686_14_gram901_run0 := by decide +kernel

private def box27686_14_gram901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram901_run0.bind (run row27686Orientation.signs 11 0x96b898b69873967197318621762198409740914086b9))).map Grid.toRows)
private def box27686_14_gram901_run32 : Option (Grid 12) := box27686_14_gram901_run32Rows.map Grid.ofRows
private theorem box27686_14_gram901_run32_eq : (box27686_14_gram901_run0.bind (run row27686Orientation.signs 11 0x96b898b69873967197318621762198409740914086b9)) = box27686_14_gram901_run32 := by decide +kernel

private theorem box27686_14_gram901_run : box27686_14_gram899_right.bind (run row27686Orientation.signs 43 0x96b898b69873967197318621762198409740914086b961a590a3849382732173914396718471a6514031a621762132a0a94098409740914084a743a761a5a67587a380a3a273a073807387a175a182a1a471a051a341) = box27686_14_gram901_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b69873967197318621762198409740914086b961a590a3849382732173914396718471a6514031a621762132a0a94098409740914084a743a761a5a67587a380a3a273a073807387a175a182a1a471a051a341 box27686_14_gram901_run0_eq (box27686_14_gram901_run32_eq)

def box27686_14_gram901 : Tree 12 := .close 43 0x96b898b69873967197318621762198409740914086b961a590a3849382732173914396718471a6514031a621762132a0a94098409740914084a743a761a5a67587a380a3a273a073807387a175a182a1a471a051a341
private theorem box27686_14_gram901_checked : box27686_14_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram899_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram901_run (by decide +kernel)

def box27686_14_gram899 : Tree 12 := .split 40 0x61a5a62161a5a62161a576a2a62161a5a62161a58493a621984061a5849382738073a6536352984084a787a3a273527321738073507363725371a3419731503140313270914375a1a471537143717031 1 10 (148617386513093) box27686_14_gram900 box27686_14_gram901
private theorem box27686_14_gram899_checked : box27686_14_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram895_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram899_run box27686_14_gram899_left_eq box27686_14_gram899_right_eq box27686_14_gram900_checked box27686_14_gram901_checked

def box27686_14_gram895 : Tree 12 := .split 1 0x87a3 1 7 (-79087867400196) box27686_14_gram896 box27686_14_gram899
private theorem box27686_14_gram895_checked : box27686_14_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram887_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram895_run box27686_14_gram895_left_eq box27686_14_gram895_right_eq box27686_14_gram896_checked box27686_14_gram899_checked

def box27686_14_gram887 : Tree 12 := .split 2 0x75a1a341 3 7 (27071641644031) box27686_14_gram888 box27686_14_gram895
theorem box27686_14_gram887_checked : box27686_14_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram873_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram887_run box27686_14_gram887_left_eq box27686_14_gram887_right_eq box27686_14_gram888_checked box27686_14_gram895_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
