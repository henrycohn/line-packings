module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram703_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_2_gram704_run0 : Option (Grid 12) := box27686_2_gram704_run0Rows.map Grid.ofRows
private theorem box27686_2_gram704_run0_eq : (box27686_2_gram703_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_2_gram704_run0 := by decide +kernel

private theorem box27686_2_gram704_run : box27686_2_gram703_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_2_gram704_run0 :=
  box27686_2_gram704_run0_eq

private def box27686_2_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram704_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram704_left : Option (Grid 12) := box27686_2_gram704_leftRows.map Grid.ofRows
private theorem box27686_2_gram704_left_eq : splitChild? row27686Orientation.signs box27686_2_gram704_run0 0 0 1 10 (133219048460435) false = box27686_2_gram704_left := by decide +kernel

private def box27686_2_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram704_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram704_right : Option (Grid 12) := box27686_2_gram704_rightRows.map Grid.ofRows
private theorem box27686_2_gram704_right_eq : splitChild? row27686Orientation.signs box27686_2_gram704_run0 0 0 1 10 (133219048460435) true = box27686_2_gram704_right := by decide +kernel

private def box27686_2_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram704_left.bind (run row27686Orientation.signs 4 0x43a7a974a471a371))).map Grid.toRows)
private def box27686_2_gram705_run0 : Option (Grid 12) := box27686_2_gram705_run0Rows.map Grid.ofRows
private theorem box27686_2_gram705_run0_eq : (box27686_2_gram704_left.bind (run row27686Orientation.signs 4 0x43a7a974a471a371)) = box27686_2_gram705_run0 := by decide +kernel

private theorem box27686_2_gram705_run : box27686_2_gram704_left.bind (run row27686Orientation.signs 4 0x43a7a974a471a371) = box27686_2_gram705_run0 :=
  box27686_2_gram705_run0_eq

private def box27686_2_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram705_run0 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram705_left : Option (Grid 12) := box27686_2_gram705_leftRows.map Grid.ofRows
private theorem box27686_2_gram705_left_eq : splitChild? row27686Orientation.signs box27686_2_gram705_run0 0 0 3 7 (70909319857051) false = box27686_2_gram705_left := by decide +kernel

private def box27686_2_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram705_run0 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram705_right : Option (Grid 12) := box27686_2_gram705_rightRows.map Grid.ofRows
private theorem box27686_2_gram705_right_eq : splitChild? row27686Orientation.signs box27686_2_gram705_run0 0 0 3 7 (70909319857051) true = box27686_2_gram705_right := by decide +kernel

private def box27686_2_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram705_left.bind (run row27686Orientation.signs 6 0x4031923087a3a37143713270))).map Grid.toRows)
private def box27686_2_gram706_run0 : Option (Grid 12) := box27686_2_gram706_run0Rows.map Grid.ofRows
private theorem box27686_2_gram706_run0_eq : (box27686_2_gram705_left.bind (run row27686Orientation.signs 6 0x4031923087a3a37143713270)) = box27686_2_gram706_run0 := by decide +kernel

private theorem box27686_2_gram706_run : box27686_2_gram705_left.bind (run row27686Orientation.signs 6 0x4031923087a3a37143713270) = box27686_2_gram706_run0 :=
  box27686_2_gram706_run0_eq

private def box27686_2_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram706_run0 0 0 1 7 (-50242228498879) false).map Grid.toRows)
private def box27686_2_gram706_left : Option (Grid 12) := box27686_2_gram706_leftRows.map Grid.ofRows
private theorem box27686_2_gram706_left_eq : splitChild? row27686Orientation.signs box27686_2_gram706_run0 0 0 1 7 (-50242228498879) false = box27686_2_gram706_left := by decide +kernel

private def box27686_2_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram706_run0 0 0 1 7 (-50242228498879) true).map Grid.toRows)
private def box27686_2_gram706_right : Option (Grid 12) := box27686_2_gram706_rightRows.map Grid.ofRows
private theorem box27686_2_gram706_right_eq : splitChild? row27686Orientation.signs box27686_2_gram706_run0 0 0 1 7 (-50242228498879) true = box27686_2_gram706_right := by decide +kernel

private def box27686_2_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram706_left.bind (run row27686Orientation.signs 32 0x21b661a5b265b184b573b27352732173b753a632b78163b9b398b198a387a273967287419731984084a7a387b79491749783b183807387a1a48184718741903192a0b3988193984091408493a983a27363728471403198a084a03270a94087a38473a07380739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram707_run0 : Option (Grid 12) := box27686_2_gram707_run0Rows.map Grid.ofRows
private theorem box27686_2_gram707_run0_eq : (box27686_2_gram706_left.bind (run row27686Orientation.signs 32 0x21b661a5b265b184b573b27352732173b753a632b78163b9b398b198a387a273967287419731984084a7a387b79491749783b183807387a1a48184718741903192a0b3988193984091408493a983a27363728471403198a084a03270a94087a38473a07380739143a07287a175a1a471a37143717031)) = box27686_2_gram707_run0 := by decide +kernel

private def box27686_2_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram707_run0.bind (run row27686Orientation.signs 27 0x21b661a5b265b184b573b27352732173b753a632b78163b9b398b198a387a273967287419731984084a7a387b79491749783b1838073))).map Grid.toRows)
private def box27686_2_gram707_run32 : Option (Grid 12) := box27686_2_gram707_run32Rows.map Grid.ofRows
private theorem box27686_2_gram707_run32_eq : (box27686_2_gram707_run0.bind (run row27686Orientation.signs 27 0x21b661a5b265b184b573b27352732173b753a632b78163b9b398b198a387a273967287419731984084a7a387b79491749783b1838073)) = box27686_2_gram707_run32 := by decide +kernel

private theorem box27686_2_gram707_run : box27686_2_gram706_left.bind (run row27686Orientation.signs 59 0x21b661a5b265b184b573b27352732173b753a632b78163b9b398b198a387a273967287419731984084a7a387b79491749783b183807387a1a48184718741903192a0b3988193984091408493a983a27363728471403198a084a03270a94087a38473a07380739143a07287a175a1a471a37143717031) = box27686_2_gram707_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x21b661a5b265b184b573b27352732173b753a632b78163b9b398b198a387a273967287419731984084a7a387b79491749783b183807387a1a48184718741903192a0b3988193984091408493a983a27363728471403198a084a03270a94087a38473a07380739143a07287a175a1a471a37143717031 box27686_2_gram707_run0_eq (box27686_2_gram707_run32_eq)

def box27686_2_gram707 : Tree 12 := .close 59 0x21b661a5b265b184b573b27352732173b753a632b78163b9b398b198a387a273967287419731984084a7a387b79491749783b183807387a1a48184718741903192a0b3988193984091408493a983a27363728471403198a084a03270a94087a38473a07380739143a07287a175a1a471a37143717031
private theorem box27686_2_gram707_checked : box27686_2_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram706_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram707_run (by decide +kernel)

private def box27686_2_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram706_right.bind (run row27686Orientation.signs 32 0x7691768196719761762186b996b861a59671a6218621984061a5a273765384718741a62184a0321061a58193a27382732173a653635298409140632032108493527321738073607253719731403198a084a03270a94087a38473a07380739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram708_run0 : Option (Grid 12) := box27686_2_gram708_run0Rows.map Grid.ofRows
private theorem box27686_2_gram708_run0_eq : (box27686_2_gram706_right.bind (run row27686Orientation.signs 32 0x7691768196719761762186b996b861a59671a6218621984061a5a273765384718741a62184a0321061a58193a27382732173a653635298409140632032108493527321738073607253719731403198a084a03270a94087a38473a07380739143a07287a175a1a471a37143717031)) = box27686_2_gram708_run0 := by decide +kernel

private def box27686_2_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram708_run0.bind (run row27686Orientation.signs 23 0x7691768196719761762186b996b861a59671a6218621984061a5a273765384718741a62184a0321061a58193a273))).map Grid.toRows)
private def box27686_2_gram708_run32 : Option (Grid 12) := box27686_2_gram708_run32Rows.map Grid.ofRows
private theorem box27686_2_gram708_run32_eq : (box27686_2_gram708_run0.bind (run row27686Orientation.signs 23 0x7691768196719761762186b996b861a59671a6218621984061a5a273765384718741a62184a0321061a58193a273)) = box27686_2_gram708_run32 := by decide +kernel

private theorem box27686_2_gram708_run : box27686_2_gram706_right.bind (run row27686Orientation.signs 55 0x7691768196719761762186b996b861a59671a6218621984061a5a273765384718741a62184a0321061a58193a27382732173a653635298409140632032108493527321738073607253719731403198a084a03270a94087a38473a07380739143a07287a175a1a471a37143717031) = box27686_2_gram708_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x7691768196719761762186b996b861a59671a6218621984061a5a273765384718741a62184a0321061a58193a27382732173a653635298409140632032108493527321738073607253719731403198a084a03270a94087a38473a07380739143a07287a175a1a471a37143717031 box27686_2_gram708_run0_eq (box27686_2_gram708_run32_eq)

def box27686_2_gram708 : Tree 12 := .close 55 0x7691768196719761762186b996b861a59671a6218621984061a5a273765384718741a62184a0321061a58193a27382732173a653635298409140632032108493527321738073607253719731403198a084a03270a94087a38473a07380739143a07287a175a1a471a37143717031
private theorem box27686_2_gram708_checked : box27686_2_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram706_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram708_run (by decide +kernel)

def box27686_2_gram706 : Tree 12 := .split 6 0x4031923087a3a37143713270 1 7 (-50242228498879) box27686_2_gram707 box27686_2_gram708
private theorem box27686_2_gram706_checked : box27686_2_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram705_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram706_run box27686_2_gram706_left_eq box27686_2_gram706_right_eq box27686_2_gram707_checked box27686_2_gram708_checked

private def box27686_2_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram705_right.bind (run row27686Orientation.signs 4 0x4031923043713270))).map Grid.toRows)
private def box27686_2_gram709_run0 : Option (Grid 12) := box27686_2_gram709_run0Rows.map Grid.ofRows
private theorem box27686_2_gram709_run0_eq : (box27686_2_gram705_right.bind (run row27686Orientation.signs 4 0x4031923043713270)) = box27686_2_gram709_run0 := by decide +kernel

private theorem box27686_2_gram709_run : box27686_2_gram705_right.bind (run row27686Orientation.signs 4 0x4031923043713270) = box27686_2_gram709_run0 :=
  box27686_2_gram709_run0_eq

private def box27686_2_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram709_run0 0 0 1 7 (-50242228498879) false).map Grid.toRows)
private def box27686_2_gram709_left : Option (Grid 12) := box27686_2_gram709_leftRows.map Grid.ofRows
private theorem box27686_2_gram709_left_eq : splitChild? row27686Orientation.signs box27686_2_gram709_run0 0 0 1 7 (-50242228498879) false = box27686_2_gram709_left := by decide +kernel

private def box27686_2_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram709_run0 0 0 1 7 (-50242228498879) true).map Grid.toRows)
private def box27686_2_gram709_right : Option (Grid 12) := box27686_2_gram709_rightRows.map Grid.ofRows
private theorem box27686_2_gram709_right_eq : splitChild? row27686Orientation.signs box27686_2_gram709_run0 0 0 1 7 (-50242228498879) true = box27686_2_gram709_right := by decide +kernel

private def box27686_2_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram709_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b284b184a18471848174b573b2738273a63287a1b781b481a4818741849063b9b398b19884a742a7a387b793b193819391739672809187419731903192a08490a980a48091809840b39884a7b18491749783807387a1874184a0819398a0914063208493a983a27321738073403198a03270a940981087a380a3a0739143a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram710_run0 : Option (Grid 12) := box27686_2_gram710_run0Rows.map Grid.ofRows
private theorem box27686_2_gram710_run0_eq : (box27686_2_gram709_left.bind (run row27686Orientation.signs 32 0x21b661a5b175b284b184a18471848174b573b2738273a63287a1b781b481a4818741849063b9b398b19884a742a7a387b793b193819391739672809187419731903192a08490a980a48091809840b39884a7b18491749783807387a1874184a0819398a0914063208493a983a27321738073403198a03270a940981087a380a3a0739143a072607275a1a471a37143717031)) = box27686_2_gram710_run0 := by decide +kernel

private def box27686_2_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram710_run0.bind (run row27686Orientation.signs 32 0x21b661a5b175b284b184a18471848174b573b2738273a63287a1b781b481a4818741849063b9b398b19884a742a7a387b793b193819391739672809187419731903192a08490a980a48091809840b39884a7))).map Grid.toRows)
private def box27686_2_gram710_run32 : Option (Grid 12) := box27686_2_gram710_run32Rows.map Grid.ofRows
private theorem box27686_2_gram710_run32_eq : (box27686_2_gram710_run0.bind (run row27686Orientation.signs 32 0x21b661a5b175b284b184a18471848174b573b2738273a63287a1b781b481a4818741849063b9b398b19884a742a7a387b793b193819391739672809187419731903192a08490a980a48091809840b39884a7)) = box27686_2_gram710_run32 := by decide +kernel

private def box27686_2_gram710_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram710_run32.bind (run row27686Orientation.signs 9 0x21b661a5b175b284b184a18471848174b573))).map Grid.toRows)
private def box27686_2_gram710_run64 : Option (Grid 12) := box27686_2_gram710_run64Rows.map Grid.ofRows
private theorem box27686_2_gram710_run64_eq : (box27686_2_gram710_run32.bind (run row27686Orientation.signs 9 0x21b661a5b175b284b184a18471848174b573)) = box27686_2_gram710_run64 := by decide +kernel

private theorem box27686_2_gram710_run : box27686_2_gram709_left.bind (run row27686Orientation.signs 73 0x21b661a5b175b284b184a18471848174b573b2738273a63287a1b781b481a4818741849063b9b398b19884a742a7a387b793b193819391739672809187419731903192a08490a980a48091809840b39884a7b18491749783807387a1874184a0819398a0914063208493a983a27321738073403198a03270a940981087a380a3a0739143a072607275a1a471a37143717031) = box27686_2_gram710_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x21b661a5b175b284b184a18471848174b573b2738273a63287a1b781b481a4818741849063b9b398b19884a742a7a387b793b193819391739672809187419731903192a08490a980a48091809840b39884a7b18491749783807387a1874184a0819398a0914063208493a983a27321738073403198a03270a940981087a380a3a0739143a072607275a1a471a37143717031 box27686_2_gram710_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x21b661a5b175b284b184a18471848174b573b2738273a63287a1b781b481a4818741849063b9b398b19884a742a7a387b793b193819391739672809187419731903192a08490a980a48091809840b39884a7 box27686_2_gram710_run32_eq (box27686_2_gram710_run64_eq))

def box27686_2_gram710 : Tree 12 := .close 73 0x21b661a5b175b284b184a18471848174b573b2738273a63287a1b781b481a4818741849063b9b398b19884a742a7a387b793b193819391739672809187419731903192a08490a980a48091809840b39884a7b18491749783807387a1874184a0819398a0914063208493a983a27321738073403198a03270a940981087a380a3a0739143a072607275a1a471a37143717031
private theorem box27686_2_gram710_checked : box27686_2_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram709_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram710_run (by decide +kernel)

private def box27686_2_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram709_right.bind (run row27686Orientation.signs 32 0x819391739174978387a1819391739174978387a181939174978387a19840819380739174978387a181939840534184a09140632084932173807354715371403198a03270a940984084a787a3a07380739143a072607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram711_run0 : Option (Grid 12) := box27686_2_gram711_run0Rows.map Grid.ofRows
private theorem box27686_2_gram711_run0_eq : (box27686_2_gram709_right.bind (run row27686Orientation.signs 32 0x819391739174978387a1819391739174978387a181939174978387a19840819380739174978387a181939840534184a09140632084932173807354715371403198a03270a940984084a787a3a07380739143a072607287a175a1a471a37143717031)) = box27686_2_gram711_run0 := by decide +kernel

private def box27686_2_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram711_run0.bind (run row27686Orientation.signs 17 0x819391739174978387a1819391739174978387a181939174978387a1984081938073))).map Grid.toRows)
private def box27686_2_gram711_run32 : Option (Grid 12) := box27686_2_gram711_run32Rows.map Grid.ofRows
private theorem box27686_2_gram711_run32_eq : (box27686_2_gram711_run0.bind (run row27686Orientation.signs 17 0x819391739174978387a1819391739174978387a181939174978387a1984081938073)) = box27686_2_gram711_run32 := by decide +kernel

private theorem box27686_2_gram711_run : box27686_2_gram709_right.bind (run row27686Orientation.signs 49 0x819391739174978387a1819391739174978387a181939174978387a19840819380739174978387a181939840534184a09140632084932173807354715371403198a03270a940984084a787a3a07380739143a072607287a175a1a471a37143717031) = box27686_2_gram711_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x819391739174978387a1819391739174978387a181939174978387a19840819380739174978387a181939840534184a09140632084932173807354715371403198a03270a940984084a787a3a07380739143a072607287a175a1a471a37143717031 box27686_2_gram711_run0_eq (box27686_2_gram711_run32_eq)

private def box27686_2_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram711_run32 0 0 1 10 (121365217037355) false).map Grid.toRows)
private def box27686_2_gram711_left : Option (Grid 12) := box27686_2_gram711_leftRows.map Grid.ofRows
private theorem box27686_2_gram711_left_eq : splitChild? row27686Orientation.signs box27686_2_gram711_run32 0 0 1 10 (121365217037355) false = box27686_2_gram711_left := by decide +kernel

private def box27686_2_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram711_run32 0 0 1 10 (121365217037355) true).map Grid.toRows)
private def box27686_2_gram711_right : Option (Grid 12) := box27686_2_gram711_rightRows.map Grid.ofRows
private theorem box27686_2_gram711_right_eq : splitChild? row27686Orientation.signs box27686_2_gram711_run32 0 0 1 10 (121365217037355) true = box27686_2_gram711_right := by decide +kernel

private def box27686_2_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram711_left.bind (run row27686Orientation.signs 32 0x8261862186b996b886a561a5819385739173a65396726352857153718741973192a0849098409174a9839783a27382735273a073807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_2_gram712_run0 : Option (Grid 12) := box27686_2_gram712_run0Rows.map Grid.ofRows
private theorem box27686_2_gram712_run0_eq : (box27686_2_gram711_left.bind (run row27686Orientation.signs 32 0x8261862186b996b886a561a5819385739173a65396726352857153718741973192a0849098409174a9839783a27382735273a073807387a175a184a1a471a371)) = box27686_2_gram712_run0 := by decide +kernel

private theorem box27686_2_gram712_run : box27686_2_gram711_left.bind (run row27686Orientation.signs 32 0x8261862186b996b886a561a5819385739173a65396726352857153718741973192a0849098409174a9839783a27382735273a073807387a175a184a1a471a371) = box27686_2_gram712_run0 :=
  box27686_2_gram712_run0_eq

def box27686_2_gram712 : Tree 12 := .close 32 0x8261862186b996b886a561a5819385739173a65396726352857153718741973192a0849098409174a9839783a27382735273a073807387a175a184a1a471a371
private theorem box27686_2_gram712_checked : box27686_2_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram711_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram712_run (by decide +kernel)

private def box27686_2_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram711_right.bind (run row27686Orientation.signs 30 0x98b6967586759574967176219840861061a584938073a65376929672635295718571847154715371973192a0a9839783a2735273a07387a175a1a371))).map Grid.toRows)
private def box27686_2_gram713_run0 : Option (Grid 12) := box27686_2_gram713_run0Rows.map Grid.ofRows
private theorem box27686_2_gram713_run0_eq : (box27686_2_gram711_right.bind (run row27686Orientation.signs 30 0x98b6967586759574967176219840861061a584938073a65376929672635295718571847154715371973192a0a9839783a2735273a07387a175a1a371)) = box27686_2_gram713_run0 := by decide +kernel

private theorem box27686_2_gram713_run : box27686_2_gram711_right.bind (run row27686Orientation.signs 30 0x98b6967586759574967176219840861061a584938073a65376929672635295718571847154715371973192a0a9839783a2735273a07387a175a1a371) = box27686_2_gram713_run0 :=
  box27686_2_gram713_run0_eq

def box27686_2_gram713 : Tree 12 := .close 30 0x98b6967586759574967176219840861061a584938073a65376929672635295718571847154715371973192a0a9839783a2735273a07387a175a1a371
private theorem box27686_2_gram713_checked : box27686_2_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram711_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram713_run (by decide +kernel)

def box27686_2_gram711 : Tree 12 := .split 49 0x819391739174978387a1819391739174978387a181939174978387a19840819380739174978387a181939840534184a09140632084932173807354715371403198a03270a940984084a787a3a07380739143a072607287a175a1a471a37143717031 1 10 (121365217037355) box27686_2_gram712 box27686_2_gram713
private theorem box27686_2_gram711_checked : box27686_2_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram709_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram711_run box27686_2_gram711_left_eq box27686_2_gram711_right_eq box27686_2_gram712_checked box27686_2_gram713_checked

def box27686_2_gram709 : Tree 12 := .split 4 0x4031923043713270 1 7 (-50242228498879) box27686_2_gram710 box27686_2_gram711
private theorem box27686_2_gram709_checked : box27686_2_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram705_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram709_run box27686_2_gram709_left_eq box27686_2_gram709_right_eq box27686_2_gram710_checked box27686_2_gram711_checked

def box27686_2_gram705 : Tree 12 := .split 4 0x43a7a974a471a371 3 7 (70909319857051) box27686_2_gram706 box27686_2_gram709
private theorem box27686_2_gram705_checked : box27686_2_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram704_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram705_run box27686_2_gram705_left_eq box27686_2_gram705_right_eq box27686_2_gram706_checked box27686_2_gram709_checked

private def box27686_2_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram704_right.bind (run row27686Orientation.signs 6 0x923061a5437587a175a154a1))).map Grid.toRows)
private def box27686_2_gram714_run0 : Option (Grid 12) := box27686_2_gram714_run0Rows.map Grid.ofRows
private theorem box27686_2_gram714_run0_eq : (box27686_2_gram704_right.bind (run row27686Orientation.signs 6 0x923061a5437587a175a154a1)) = box27686_2_gram714_run0 := by decide +kernel

private theorem box27686_2_gram714_run : box27686_2_gram704_right.bind (run row27686Orientation.signs 6 0x923061a5437587a175a154a1) = box27686_2_gram714_run0 :=
  box27686_2_gram714_run0_eq

private def box27686_2_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram714_run0 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram714_left : Option (Grid 12) := box27686_2_gram714_leftRows.map Grid.ofRows
private theorem box27686_2_gram714_left_eq : splitChild? row27686Orientation.signs box27686_2_gram714_run0 0 0 3 7 (70909319857051) false = box27686_2_gram714_left := by decide +kernel

private def box27686_2_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram714_run0 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram714_right : Option (Grid 12) := box27686_2_gram714_rightRows.map Grid.ofRows
private theorem box27686_2_gram714_right_eq : splitChild? row27686Orientation.signs box27686_2_gram714_run0 0 0 3 7 (70909319857051) true = box27686_2_gram714_right := by decide +kernel

private def box27686_2_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram714_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_2_gram715_run0 : Option (Grid 12) := box27686_2_gram715_run0Rows.map Grid.ofRows
private theorem box27686_2_gram715_run0_eq : (box27686_2_gram714_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_2_gram715_run0 := by decide +kernel

private theorem box27686_2_gram715_run : box27686_2_gram714_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_2_gram715_run0 :=
  box27686_2_gram715_run0_eq

private def box27686_2_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram715_run0 0 0 1 7 (-50242228498879) false).map Grid.toRows)
private def box27686_2_gram715_left : Option (Grid 12) := box27686_2_gram715_leftRows.map Grid.ofRows
private theorem box27686_2_gram715_left_eq : splitChild? row27686Orientation.signs box27686_2_gram715_run0 0 0 1 7 (-50242228498879) false = box27686_2_gram715_left := by decide +kernel

private def box27686_2_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram715_run0 0 0 1 7 (-50242228498879) true).map Grid.toRows)
private def box27686_2_gram715_right : Option (Grid 12) := box27686_2_gram715_rightRows.map Grid.ofRows
private theorem box27686_2_gram715_right_eq : splitChild? row27686Orientation.signs box27686_2_gram715_run0 0 0 1 7 (-50242228498879) true = box27686_2_gram715_right := by decide +kernel

private def box27686_2_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram715_left.bind (run row27686Orientation.signs 32 0x32a7a283a382826186b998b696718621762186b961759671762198a0974061a576a29741a621914061a5a27382732173a653635232a0a940a2735273637232a0984076a2a0515031a27380739143904353714031327084a743a787a35073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram716_run0 : Option (Grid 12) := box27686_2_gram716_run0Rows.map Grid.ofRows
private theorem box27686_2_gram716_run0_eq : (box27686_2_gram715_left.bind (run row27686Orientation.signs 32 0x32a7a283a382826186b998b696718621762186b961759671762198a0974061a576a29741a621914061a5a27382732173a653635232a0a940a2735273637232a0984076a2a0515031a27380739143904353714031327084a743a787a35073a07275a1a471a37143717031)) = box27686_2_gram716_run0 := by decide +kernel

private def box27686_2_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram716_run0.bind (run row27686Orientation.signs 21 0x32a7a283a382826186b998b696718621762186b961759671762198a0974061a576a29741a621914061a5))).map Grid.toRows)
private def box27686_2_gram716_run32 : Option (Grid 12) := box27686_2_gram716_run32Rows.map Grid.ofRows
private theorem box27686_2_gram716_run32_eq : (box27686_2_gram716_run0.bind (run row27686Orientation.signs 21 0x32a7a283a382826186b998b696718621762186b961759671762198a0974061a576a29741a621914061a5)) = box27686_2_gram716_run32 := by decide +kernel

private theorem box27686_2_gram716_run : box27686_2_gram715_left.bind (run row27686Orientation.signs 53 0x32a7a283a382826186b998b696718621762186b961759671762198a0974061a576a29741a621914061a5a27382732173a653635232a0a940a2735273637232a0984076a2a0515031a27380739143904353714031327084a743a787a35073a07275a1a471a37143717031) = box27686_2_gram716_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x32a7a283a382826186b998b696718621762186b961759671762198a0974061a576a29741a621914061a5a27382732173a653635232a0a940a2735273637232a0984076a2a0515031a27380739143904353714031327084a743a787a35073a07275a1a471a37143717031 box27686_2_gram716_run0_eq (box27686_2_gram716_run32_eq)

def box27686_2_gram716 : Tree 12 := .close 53 0x32a7a283a382826186b998b696718621762186b961759671762198a0974061a576a29741a621914061a5a27382732173a653635232a0a940a2735273637232a0984076a2a0515031a27380739143904353714031327084a743a787a35073a07275a1a471a37143717031
private theorem box27686_2_gram716_checked : box27686_2_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram715_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram716_run (by decide +kernel)

private def box27686_2_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram715_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762198a061a587a380a32173a0738073a372705197315031a62132a0a940914021a761a5a2732173a0735073a653a3726352403132a063203210a27352732173a0739143a072607275a1a471a371537143717031))).map Grid.toRows)
private def box27686_2_gram717_run0 : Option (Grid 12) := box27686_2_gram717_run0Rows.map Grid.ofRows
private theorem box27686_2_gram717_run0_eq : (box27686_2_gram715_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762198a061a587a380a32173a0738073a372705197315031a62132a0a940914021a761a5a2732173a0735073a653a3726352403132a063203210a27352732173a0739143a072607275a1a471a371537143717031)) = box27686_2_gram717_run0 := by decide +kernel

private def box27686_2_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram717_run0.bind (run row27686Orientation.signs 14 0x96b898b696718671762198a061a587a380a32173a0738073a3727051))).map Grid.toRows)
private def box27686_2_gram717_run32 : Option (Grid 12) := box27686_2_gram717_run32Rows.map Grid.ofRows
private theorem box27686_2_gram717_run32_eq : (box27686_2_gram717_run0.bind (run row27686Orientation.signs 14 0x96b898b696718671762198a061a587a380a32173a0738073a3727051)) = box27686_2_gram717_run32 := by decide +kernel

private theorem box27686_2_gram717_run : box27686_2_gram715_right.bind (run row27686Orientation.signs 46 0x96b898b696718671762198a061a587a380a32173a0738073a372705197315031a62132a0a940914021a761a5a2732173a0735073a653a3726352403132a063203210a27352732173a0739143a072607275a1a471a371537143717031) = box27686_2_gram717_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b898b696718671762198a061a587a380a32173a0738073a372705197315031a62132a0a940914021a761a5a2732173a0735073a653a3726352403132a063203210a27352732173a0739143a072607275a1a471a371537143717031 box27686_2_gram717_run0_eq (box27686_2_gram717_run32_eq)

def box27686_2_gram717 : Tree 12 := .close 46 0x96b898b696718671762198a061a587a380a32173a0738073a372705197315031a62132a0a940914021a761a5a2732173a0735073a653a3726352403132a063203210a27352732173a0739143a072607275a1a471a371537143717031
private theorem box27686_2_gram717_checked : box27686_2_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram715_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram717_run (by decide +kernel)

def box27686_2_gram715 : Tree 12 := .split 2 0x32707031 1 7 (-50242228498879) box27686_2_gram716 box27686_2_gram717
private theorem box27686_2_gram715_checked : box27686_2_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram714_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram715_run box27686_2_gram715_left_eq box27686_2_gram715_right_eq box27686_2_gram716_checked box27686_2_gram717_checked

private def box27686_2_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram714_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_2_gram718_run0 : Option (Grid 12) := box27686_2_gram718_run0Rows.map Grid.ofRows
private theorem box27686_2_gram718_run0_eq : (box27686_2_gram714_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_2_gram718_run0 := by decide +kernel

private theorem box27686_2_gram718_run : box27686_2_gram714_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_2_gram718_run0 :=
  box27686_2_gram718_run0_eq

private def box27686_2_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram718_run0 0 0 1 7 (-50242228498879) false).map Grid.toRows)
private def box27686_2_gram718_left : Option (Grid 12) := box27686_2_gram718_leftRows.map Grid.ofRows
private theorem box27686_2_gram718_left_eq : splitChild? row27686Orientation.signs box27686_2_gram718_run0 0 0 1 7 (-50242228498879) false = box27686_2_gram718_left := by decide +kernel

private def box27686_2_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram718_run0 0 0 1 7 (-50242228498879) true).map Grid.toRows)
private def box27686_2_gram718_right : Option (Grid 12) := box27686_2_gram718_rightRows.map Grid.ofRows
private theorem box27686_2_gram718_right_eq : splitChild? row27686Orientation.signs box27686_2_gram718_run0 0 0 1 7 (-50242228498879) true = box27686_2_gram718_right := by decide +kernel

private def box27686_2_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram718_left.bind (run row27686Orientation.signs 23 0x84939840849384a0a9409840a05150312173904353714031327084a743a780735043a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram719_run0 : Option (Grid 12) := box27686_2_gram719_run0Rows.map Grid.ofRows
private theorem box27686_2_gram719_run0_eq : (box27686_2_gram718_left.bind (run row27686Orientation.signs 23 0x84939840849384a0a9409840a05150312173904353714031327084a743a780735043a07275a1a471a37143717031)) = box27686_2_gram719_run0 := by decide +kernel

private theorem box27686_2_gram719_run : box27686_2_gram718_left.bind (run row27686Orientation.signs 23 0x84939840849384a0a9409840a05150312173904353714031327084a743a780735043a07275a1a471a37143717031) = box27686_2_gram719_run0 :=
  box27686_2_gram719_run0_eq

private def box27686_2_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram719_run0 0 0 1 10 (145072879883514) false).map Grid.toRows)
private def box27686_2_gram719_left : Option (Grid 12) := box27686_2_gram719_leftRows.map Grid.ofRows
private theorem box27686_2_gram719_left_eq : splitChild? row27686Orientation.signs box27686_2_gram719_run0 0 0 1 10 (145072879883514) false = box27686_2_gram719_left := by decide +kernel

private def box27686_2_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram719_run0 0 0 1 10 (145072879883514) true).map Grid.toRows)
private def box27686_2_gram719_right : Option (Grid 12) := box27686_2_gram719_rightRows.map Grid.ofRows
private theorem box27686_2_gram719_right_eq : splitChild? row27686Orientation.signs box27686_2_gram719_run0 0 0 1 10 (145072879883514) true = box27686_2_gram719_right := by decide +kernel

private def box27686_2_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram719_left.bind (run row27686Orientation.signs 32 0x7165618282618621762121a086b996b821a761a598a38193a27382737692967287a1a0515031a621862192a032a0a9409840974082a721a761a58193a9839783a2738273217398439143904376a2537187414031a62198a084a032a043a721a787a380a3a27375a1a471a371))).map Grid.toRows)
private def box27686_2_gram720_run0 : Option (Grid 12) := box27686_2_gram720_run0Rows.map Grid.ofRows
private theorem box27686_2_gram720_run0_eq : (box27686_2_gram719_left.bind (run row27686Orientation.signs 32 0x7165618282618621762121a086b996b821a761a598a38193a27382737692967287a1a0515031a621862192a032a0a9409840974082a721a761a58193a9839783a2738273217398439143904376a2537187414031a62198a084a032a043a721a787a380a3a27375a1a471a371)) = box27686_2_gram720_run0 := by decide +kernel

private def box27686_2_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram720_run0.bind (run row27686Orientation.signs 22 0x7165618282618621762121a086b996b821a761a598a38193a27382737692967287a1a0515031a621862192a0))).map Grid.toRows)
private def box27686_2_gram720_run32 : Option (Grid 12) := box27686_2_gram720_run32Rows.map Grid.ofRows
private theorem box27686_2_gram720_run32_eq : (box27686_2_gram720_run0.bind (run row27686Orientation.signs 22 0x7165618282618621762121a086b996b821a761a598a38193a27382737692967287a1a0515031a621862192a0)) = box27686_2_gram720_run32 := by decide +kernel

private theorem box27686_2_gram720_run : box27686_2_gram719_left.bind (run row27686Orientation.signs 54 0x7165618282618621762121a086b996b821a761a598a38193a27382737692967287a1a0515031a621862192a032a0a9409840974082a721a761a58193a9839783a2738273217398439143904376a2537187414031a62198a084a032a043a721a787a380a3a27375a1a471a371) = box27686_2_gram720_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x7165618282618621762121a086b996b821a761a598a38193a27382737692967287a1a0515031a621862192a032a0a9409840974082a721a761a58193a9839783a2738273217398439143904376a2537187414031a62198a084a032a043a721a787a380a3a27375a1a471a371 box27686_2_gram720_run0_eq (box27686_2_gram720_run32_eq)

def box27686_2_gram720 : Tree 12 := .close 54 0x7165618282618621762121a086b996b821a761a598a38193a27382737692967287a1a0515031a621862192a032a0a9409840974082a721a761a58193a9839783a2738273217398439143904376a2537187414031a62198a084a032a043a721a787a380a3a27375a1a471a371
private theorem box27686_2_gram720_checked : box27686_2_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram719_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram720_run (by decide +kernel)

private def box27686_2_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram719_right.bind (run row27686Orientation.signs 32 0x97659674957497a395a375a36493a983a382a372967164718261645176216321a9402130321043a721a786a561a597a382a390a381938573a27382739143a37254715371a62198a032a0a940914021306320321032a721a761a5a67587a390a380a3a983a273807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_2_gram721_run0 : Option (Grid 12) := box27686_2_gram721_run0Rows.map Grid.ofRows
private theorem box27686_2_gram721_run0_eq : (box27686_2_gram719_right.bind (run row27686Orientation.signs 32 0x97659674957497a395a375a36493a983a382a372967164718261645176216321a9402130321043a721a786a561a597a382a390a381938573a27382739143a37254715371a62198a032a0a940914021306320321032a721a761a5a67587a390a380a3a983a273807387a175a1a471a371a051)) = box27686_2_gram721_run0 := by decide +kernel

private def box27686_2_gram721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram721_run0.bind (run row27686Orientation.signs 25 0x97659674957497a395a375a36493a983a382a372967164718261645176216321a9402130321043a721a786a561a597a382a3))).map Grid.toRows)
private def box27686_2_gram721_run32 : Option (Grid 12) := box27686_2_gram721_run32Rows.map Grid.ofRows
private theorem box27686_2_gram721_run32_eq : (box27686_2_gram721_run0.bind (run row27686Orientation.signs 25 0x97659674957497a395a375a36493a983a382a372967164718261645176216321a9402130321043a721a786a561a597a382a3)) = box27686_2_gram721_run32 := by decide +kernel

private theorem box27686_2_gram721_run : box27686_2_gram719_right.bind (run row27686Orientation.signs 57 0x97659674957497a395a375a36493a983a382a372967164718261645176216321a9402130321043a721a786a561a597a382a390a381938573a27382739143a37254715371a62198a032a0a940914021306320321032a721a761a5a67587a390a380a3a983a273807387a175a1a471a371a051) = box27686_2_gram721_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x97659674957497a395a375a36493a983a382a372967164718261645176216321a9402130321043a721a786a561a597a382a390a381938573a27382739143a37254715371a62198a032a0a940914021306320321032a721a761a5a67587a390a380a3a983a273807387a175a1a471a371a051 box27686_2_gram721_run0_eq (box27686_2_gram721_run32_eq)

def box27686_2_gram721 : Tree 12 := .close 57 0x97659674957497a395a375a36493a983a382a372967164718261645176216321a9402130321043a721a786a561a597a382a390a381938573a27382739143a37254715371a62198a032a0a940914021306320321032a721a761a5a67587a390a380a3a983a273807387a175a1a471a371a051
private theorem box27686_2_gram721_checked : box27686_2_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram719_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram721_run (by decide +kernel)

def box27686_2_gram719 : Tree 12 := .split 23 0x84939840849384a0a9409840a05150312173904353714031327084a743a780735043a07275a1a471a37143717031 1 10 (145072879883514) box27686_2_gram720 box27686_2_gram721
private theorem box27686_2_gram719_checked : box27686_2_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram718_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram719_run box27686_2_gram719_left_eq box27686_2_gram719_right_eq box27686_2_gram720_checked box27686_2_gram721_checked

private def box27686_2_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram718_right.bind (run row27686Orientation.signs 32 0x90a898b680739671867176212130321021a761a587a3a273a3729741a62132a0a9402130321021a7a2732173a073a3729731403132a032a7a273a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_2_gram722_run0 : Option (Grid 12) := box27686_2_gram722_run0Rows.map Grid.ofRows
private theorem box27686_2_gram722_run0_eq : (box27686_2_gram718_right.bind (run row27686Orientation.signs 32 0x90a898b680739671867176212130321021a761a587a3a273a3729741a62132a0a9402130321021a7a2732173a073a3729731403132a032a7a273a0739143a072a471a37143717031)) = box27686_2_gram722_run0 := by decide +kernel

private def box27686_2_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram722_run0.bind (run row27686Orientation.signs 4 0x90a898b680739671))).map Grid.toRows)
private def box27686_2_gram722_run32 : Option (Grid 12) := box27686_2_gram722_run32Rows.map Grid.ofRows
private theorem box27686_2_gram722_run32_eq : (box27686_2_gram722_run0.bind (run row27686Orientation.signs 4 0x90a898b680739671)) = box27686_2_gram722_run32 := by decide +kernel

private theorem box27686_2_gram722_run : box27686_2_gram718_right.bind (run row27686Orientation.signs 36 0x90a898b680739671867176212130321021a761a587a3a273a3729741a62132a0a9402130321021a7a2732173a073a3729731403132a032a7a273a0739143a072a471a37143717031) = box27686_2_gram722_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x90a898b680739671867176212130321021a761a587a3a273a3729741a62132a0a9402130321021a7a2732173a073a3729731403132a032a7a273a0739143a072a471a37143717031 box27686_2_gram722_run0_eq (box27686_2_gram722_run32_eq)

def box27686_2_gram722 : Tree 12 := .close 36 0x90a898b680739671867176212130321021a761a587a3a273a3729741a62132a0a9402130321021a7a2732173a073a3729731403132a032a7a273a0739143a072a471a37143717031
private theorem box27686_2_gram722_checked : box27686_2_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram718_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram722_run (by decide +kernel)

def box27686_2_gram718 : Tree 12 := .split 2 0x32707031 1 7 (-50242228498879) box27686_2_gram719 box27686_2_gram722
private theorem box27686_2_gram718_checked : box27686_2_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram714_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram718_run box27686_2_gram718_left_eq box27686_2_gram718_right_eq box27686_2_gram719_checked box27686_2_gram722_checked

def box27686_2_gram714 : Tree 12 := .split 6 0x923061a5437587a175a154a1 3 7 (70909319857051) box27686_2_gram715 box27686_2_gram718
private theorem box27686_2_gram714_checked : box27686_2_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram704_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram714_run box27686_2_gram714_left_eq box27686_2_gram714_right_eq box27686_2_gram715_checked box27686_2_gram718_checked

def box27686_2_gram704 : Tree 12 := .split 1 0x7031 1 10 (133219048460435) box27686_2_gram705 box27686_2_gram714
theorem box27686_2_gram704_checked : box27686_2_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram703_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram704_run box27686_2_gram704_left_eq box27686_2_gram704_right_eq box27686_2_gram705_checked box27686_2_gram714_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
