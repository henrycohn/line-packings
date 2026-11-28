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
private theorem box27686_2_gram644_run : box27686_2_gram643_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram643_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram643_left

private def box27686_2_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram643_left 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram644_left : Option (Grid 12) := box27686_2_gram644_leftRows.map Grid.ofRows
private theorem box27686_2_gram644_left_eq : splitChild? row27686Orientation.signs box27686_2_gram643_left 0 0 1 7 (-85803722768117) false = box27686_2_gram644_left := by decide +kernel

private def box27686_2_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram643_left 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram644_right : Option (Grid 12) := box27686_2_gram644_rightRows.map Grid.ofRows
private theorem box27686_2_gram644_right_eq : splitChild? row27686Orientation.signs box27686_2_gram643_left 0 0 1 7 (-85803722768117) true = box27686_2_gram644_right := by decide +kernel

private def box27686_2_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram644_left.bind (run row27686Orientation.signs 10 0x95415431a9745073a47154714371973175317031))).map Grid.toRows)
private def box27686_2_gram645_run0 : Option (Grid 12) := box27686_2_gram645_run0Rows.map Grid.ofRows
private theorem box27686_2_gram645_run0_eq : (box27686_2_gram644_left.bind (run row27686Orientation.signs 10 0x95415431a9745073a47154714371973175317031)) = box27686_2_gram645_run0 := by decide +kernel

private theorem box27686_2_gram645_run : box27686_2_gram644_left.bind (run row27686Orientation.signs 10 0x95415431a9745073a47154714371973175317031) = box27686_2_gram645_run0 :=
  box27686_2_gram645_run0_eq

private def box27686_2_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram645_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram645_left : Option (Grid 12) := box27686_2_gram645_leftRows.map Grid.ofRows
private theorem box27686_2_gram645_left_eq : splitChild? row27686Orientation.signs box27686_2_gram645_run0 0 0 1 10 (133219048460435) false = box27686_2_gram645_left := by decide +kernel

private def box27686_2_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram645_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram645_right : Option (Grid 12) := box27686_2_gram645_rightRows.map Grid.ofRows
private theorem box27686_2_gram645_right_eq : splitChild? row27686Orientation.signs box27686_2_gram645_run0 0 0 1 10 (133219048460435) true = box27686_2_gram645_right := by decide +kernel

private def box27686_2_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram645_left.bind (run row27686Orientation.signs 8 0xa983a3414031435175a154a1a471a051))).map Grid.toRows)
private def box27686_2_gram646_run0 : Option (Grid 12) := box27686_2_gram646_run0Rows.map Grid.ofRows
private theorem box27686_2_gram646_run0_eq : (box27686_2_gram645_left.bind (run row27686Orientation.signs 8 0xa983a3414031435175a154a1a471a051)) = box27686_2_gram646_run0 := by decide +kernel

private theorem box27686_2_gram646_run : box27686_2_gram645_left.bind (run row27686Orientation.signs 8 0xa983a3414031435175a154a1a471a051) = box27686_2_gram646_run0 :=
  box27686_2_gram646_run0_eq

private def box27686_2_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram646_run0 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram646_left : Option (Grid 12) := box27686_2_gram646_leftRows.map Grid.ofRows
private theorem box27686_2_gram646_left_eq : splitChild? row27686Orientation.signs box27686_2_gram646_run0 0 0 3 7 (70909319857051) false = box27686_2_gram646_left := by decide +kernel

private def box27686_2_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram646_run0 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram646_right : Option (Grid 12) := box27686_2_gram646_rightRows.map Grid.ofRows
private theorem box27686_2_gram646_right_eq : splitChild? row27686Orientation.signs box27686_2_gram646_run0 0 0 3 7 (70909319857051) true = box27686_2_gram646_right := by decide +kernel

private def box27686_2_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram646_left.bind (run row27686Orientation.signs 19 0xa094a983a34198a0a49090a8a98380739871a940974087a39173a073a3414031974043717031))).map Grid.toRows)
private def box27686_2_gram647_run0 : Option (Grid 12) := box27686_2_gram647_run0Rows.map Grid.ofRows
private theorem box27686_2_gram647_run0_eq : (box27686_2_gram646_left.bind (run row27686Orientation.signs 19 0xa094a983a34198a0a49090a8a98380739871a940974087a39173a073a3414031974043717031)) = box27686_2_gram647_run0 := by decide +kernel

private theorem box27686_2_gram647_run : box27686_2_gram646_left.bind (run row27686Orientation.signs 19 0xa094a983a34198a0a49090a8a98380739871a940974087a39173a073a3414031974043717031) = box27686_2_gram647_run0 :=
  box27686_2_gram647_run0_eq

def box27686_2_gram647 : Tree 12 := .close 19 0xa094a983a34198a0a49090a8a98380739871a940974087a39173a073a3414031974043717031
private theorem box27686_2_gram647_checked : box27686_2_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram646_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram647_run (by decide +kernel)

private def box27686_2_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram646_right.bind (run row27686Orientation.signs 13 0xa094a98398a0a940984084a7a3758493a0738073873175317031))).map Grid.toRows)
private def box27686_2_gram648_run0 : Option (Grid 12) := box27686_2_gram648_run0Rows.map Grid.ofRows
private theorem box27686_2_gram648_run0_eq : (box27686_2_gram646_right.bind (run row27686Orientation.signs 13 0xa094a98398a0a940984084a7a3758493a0738073873175317031)) = box27686_2_gram648_run0 := by decide +kernel

private theorem box27686_2_gram648_run : box27686_2_gram646_right.bind (run row27686Orientation.signs 13 0xa094a98398a0a940984084a7a3758493a0738073873175317031) = box27686_2_gram648_run0 :=
  box27686_2_gram648_run0_eq

def box27686_2_gram648 : Tree 12 := .close 13 0xa094a98398a0a940984084a7a3758493a0738073873175317031
private theorem box27686_2_gram648_checked : box27686_2_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram646_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram648_run (by decide +kernel)

def box27686_2_gram646 : Tree 12 := .split 8 0xa983a3414031435175a154a1a471a051 3 7 (70909319857051) box27686_2_gram647 box27686_2_gram648
private theorem box27686_2_gram646_checked : box27686_2_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram645_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram646_run box27686_2_gram646_left_eq box27686_2_gram646_right_eq box27686_2_gram647_checked box27686_2_gram648_checked

private def box27686_2_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram645_right.bind (run row27686Orientation.signs 32 0xa490a983a341403198a03270a940984084a787a380a38493a983a07343517051a3414031a37592745073985354715371435142a095408573a273a07375a154a1a471a051a341))).map Grid.toRows)
private def box27686_2_gram649_run0 : Option (Grid 12) := box27686_2_gram649_run0Rows.map Grid.ofRows
private theorem box27686_2_gram649_run0_eq : (box27686_2_gram645_right.bind (run row27686Orientation.signs 32 0xa490a983a341403198a03270a940984084a787a380a38493a983a07343517051a3414031a37592745073985354715371435142a095408573a273a07375a154a1a471a051a341)) = box27686_2_gram649_run0 := by decide +kernel

private def box27686_2_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram649_run0.bind (run row27686Orientation.signs 3 0xa490a983a341))).map Grid.toRows)
private def box27686_2_gram649_run32 : Option (Grid 12) := box27686_2_gram649_run32Rows.map Grid.ofRows
private theorem box27686_2_gram649_run32_eq : (box27686_2_gram649_run0.bind (run row27686Orientation.signs 3 0xa490a983a341)) = box27686_2_gram649_run32 := by decide +kernel

private theorem box27686_2_gram649_run : box27686_2_gram645_right.bind (run row27686Orientation.signs 35 0xa490a983a341403198a03270a940984084a787a380a38493a983a07343517051a3414031a37592745073985354715371435142a095408573a273a07375a154a1a471a051a341) = box27686_2_gram649_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa490a983a341403198a03270a940984084a787a380a38493a983a07343517051a3414031a37592745073985354715371435142a095408573a273a07375a154a1a471a051a341 box27686_2_gram649_run0_eq (box27686_2_gram649_run32_eq)

private def box27686_2_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram649_run32 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram649_left : Option (Grid 12) := box27686_2_gram649_leftRows.map Grid.ofRows
private theorem box27686_2_gram649_left_eq : splitChild? row27686Orientation.signs box27686_2_gram649_run32 0 0 3 7 (70909319857051) false = box27686_2_gram649_left := by decide +kernel

private def box27686_2_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram649_run32 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram649_right : Option (Grid 12) := box27686_2_gram649_rightRows.map Grid.ofRows
private theorem box27686_2_gram649_right_eq : splitChild? row27686Orientation.signs box27686_2_gram649_run32 0 0 3 7 (70909319857051) true = box27686_2_gram649_right := by decide +kernel

private def box27686_2_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram649_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b598b39885a787a375a3b57395738573b79253718741a34192a08490a9409840974080a995b8b39885a743a7a37598a387a375a390a3879384938193a98397838573a27352739173a07380735371a341403184a032a0a490a9409840974080a943a7a375917487a375a390a387938493a9839783a273a07380735371a341403198a084a032a0a490a940974043a7a375b79497a387a375a390a3a983a273a0738073a341403132a0a490a94043a7a37587a3a273a07353717031))).map Grid.toRows)
private def box27686_2_gram650_run0 : Option (Grid 12) := box27686_2_gram650_run0Rows.map Grid.ofRows
private theorem box27686_2_gram650_run0_eq : (box27686_2_gram649_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b598b39885a787a375a3b57395738573b79253718741a34192a08490a9409840974080a995b8b39885a743a7a37598a387a375a390a3879384938193a98397838573a27352739173a07380735371a341403184a032a0a490a9409840974080a943a7a375917487a375a390a387938493a9839783a273a07380735371a341403198a084a032a0a490a940974043a7a375b79497a387a375a390a3a983a273a0738073a341403132a0a490a94043a7a37587a3a273a07353717031)) = box27686_2_gram650_run0 := by decide +kernel

private def box27686_2_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram650_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3b598b39885a787a375a3b57395738573b79253718741a34192a08490a9409840974080a995b8b39885a743a7a37598a387a375a390a3879384938193a98397838573a27352739173a07380735371a341403184a032a0a490a9409840974080a943a7a375917487a375a390a387938493a9839783a273a0738073))).map Grid.toRows)
private def box27686_2_gram650_run32 : Option (Grid 12) := box27686_2_gram650_run32Rows.map Grid.ofRows
private theorem box27686_2_gram650_run32_eq : (box27686_2_gram650_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3b598b39885a787a375a3b57395738573b79253718741a34192a08490a9409840974080a995b8b39885a743a7a37598a387a375a390a3879384938193a98397838573a27352739173a07380735371a341403184a032a0a490a9409840974080a943a7a375917487a375a390a387938493a9839783a273a0738073)) = box27686_2_gram650_run32 := by decide +kernel

private def box27686_2_gram650_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram650_run32.bind (run row27686Orientation.signs 31 0x52b6b2a3b598b39885a787a375a3b57395738573b79253718741a34192a08490a9409840974080a995b8b39885a743a7a37598a387a375a390a387938493))).map Grid.toRows)
private def box27686_2_gram650_run64 : Option (Grid 12) := box27686_2_gram650_run64Rows.map Grid.ofRows
private theorem box27686_2_gram650_run64_eq : (box27686_2_gram650_run32.bind (run row27686Orientation.signs 31 0x52b6b2a3b598b39885a787a375a3b57395738573b79253718741a34192a08490a9409840974080a995b8b39885a743a7a37598a387a375a390a387938493)) = box27686_2_gram650_run64 := by decide +kernel

private theorem box27686_2_gram650_run : box27686_2_gram649_left.bind (run row27686Orientation.signs 95 0x52b6b2a3b598b39885a787a375a3b57395738573b79253718741a34192a08490a9409840974080a995b8b39885a743a7a37598a387a375a390a3879384938193a98397838573a27352739173a07380735371a341403184a032a0a490a9409840974080a943a7a375917487a375a390a387938493a9839783a273a07380735371a341403198a084a032a0a490a940974043a7a375b79497a387a375a390a3a983a273a0738073a341403132a0a490a94043a7a37587a3a273a07353717031) = box27686_2_gram650_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x52b6b2a3b598b39885a787a375a3b57395738573b79253718741a34192a08490a9409840974080a995b8b39885a743a7a37598a387a375a390a3879384938193a98397838573a27352739173a07380735371a341403184a032a0a490a9409840974080a943a7a375917487a375a390a387938493a9839783a273a07380735371a341403198a084a032a0a490a940974043a7a375b79497a387a375a390a3a983a273a0738073a341403132a0a490a94043a7a37587a3a273a07353717031 box27686_2_gram650_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x52b6b2a3b598b39885a787a375a3b57395738573b79253718741a34192a08490a9409840974080a995b8b39885a743a7a37598a387a375a390a3879384938193a98397838573a27352739173a07380735371a341403184a032a0a490a9409840974080a943a7a375917487a375a390a387938493a9839783a273a0738073 box27686_2_gram650_run32_eq (box27686_2_gram650_run64_eq))

def box27686_2_gram650 : Tree 12 := .close 95 0x52b6b2a3b598b39885a787a375a3b57395738573b79253718741a34192a08490a9409840974080a995b8b39885a743a7a37598a387a375a390a3879384938193a98397838573a27352739173a07380735371a341403184a032a0a490a9409840974080a943a7a375917487a375a390a387938493a9839783a273a07380735371a341403198a084a032a0a490a940974043a7a375b79497a387a375a390a3a983a273a0738073a341403132a0a490a94043a7a37587a3a273a07353717031
private theorem box27686_2_gram650_checked : box27686_2_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram649_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram650_run (by decide +kernel)

private def box27686_2_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram649_right.bind (run row27686Orientation.signs 4 0x41a771a5a1757531))).map Grid.toRows)
private def box27686_2_gram651_run0 : Option (Grid 12) := box27686_2_gram651_run0Rows.map Grid.ofRows
private theorem box27686_2_gram651_run0_eq : (box27686_2_gram649_right.bind (run row27686Orientation.signs 4 0x41a771a5a1757531)) = box27686_2_gram651_run0 := by decide +kernel

private theorem box27686_2_gram651_run : box27686_2_gram649_right.bind (run row27686Orientation.signs 4 0x41a771a5a1757531) = box27686_2_gram651_run0 :=
  box27686_2_gram651_run0_eq

def box27686_2_gram651 : Tree 12 := .close 4 0x41a771a5a1757531
private theorem box27686_2_gram651_checked : box27686_2_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram649_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram651_run (by decide +kernel)

def box27686_2_gram649 : Tree 12 := .split 35 0xa490a983a341403198a03270a940984084a787a380a38493a983a07343517051a3414031a37592745073985354715371435142a095408573a273a07375a154a1a471a051a341 3 7 (70909319857051) box27686_2_gram650 box27686_2_gram651
private theorem box27686_2_gram649_checked : box27686_2_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram645_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram649_run box27686_2_gram649_left_eq box27686_2_gram649_right_eq box27686_2_gram650_checked box27686_2_gram651_checked

def box27686_2_gram645 : Tree 12 := .split 10 0x95415431a9745073a47154714371973175317031 1 10 (133219048460435) box27686_2_gram646 box27686_2_gram649
private theorem box27686_2_gram645_checked : box27686_2_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram644_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram645_run box27686_2_gram645_left_eq box27686_2_gram645_right_eq box27686_2_gram646_checked box27686_2_gram649_checked

private def box27686_2_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram644_right.bind (run row27686Orientation.signs 7 0x92304351a9419541a47154717031))).map Grid.toRows)
private def box27686_2_gram652_run0 : Option (Grid 12) := box27686_2_gram652_run0Rows.map Grid.ofRows
private theorem box27686_2_gram652_run0_eq : (box27686_2_gram644_right.bind (run row27686Orientation.signs 7 0x92304351a9419541a47154717031)) = box27686_2_gram652_run0 := by decide +kernel

private theorem box27686_2_gram652_run : box27686_2_gram644_right.bind (run row27686Orientation.signs 7 0x92304351a9419541a47154717031) = box27686_2_gram652_run0 :=
  box27686_2_gram652_run0_eq

private def box27686_2_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram652_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram652_left : Option (Grid 12) := box27686_2_gram652_leftRows.map Grid.ofRows
private theorem box27686_2_gram652_left_eq : splitChild? row27686Orientation.signs box27686_2_gram652_run0 0 0 1 10 (133219048460435) false = box27686_2_gram652_left := by decide +kernel

private def box27686_2_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram652_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram652_right : Option (Grid 12) := box27686_2_gram652_rightRows.map Grid.ofRows
private theorem box27686_2_gram652_right_eq : splitChild? row27686Orientation.signs box27686_2_gram652_run0 0 0 1 10 (133219048460435) true = box27686_2_gram652_right := by decide +kernel

private def box27686_2_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram652_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_2_gram653_run0 : Option (Grid 12) := box27686_2_gram653_run0Rows.map Grid.ofRows
private theorem box27686_2_gram653_run0_eq : (box27686_2_gram652_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_2_gram653_run0 := by decide +kernel

private theorem box27686_2_gram653_run : box27686_2_gram652_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_2_gram653_run0 :=
  box27686_2_gram653_run0_eq

private def box27686_2_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram653_run0 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram653_left : Option (Grid 12) := box27686_2_gram653_leftRows.map Grid.ofRows
private theorem box27686_2_gram653_left_eq : splitChild? row27686Orientation.signs box27686_2_gram653_run0 0 0 3 7 (70909319857051) false = box27686_2_gram653_left := by decide +kernel

private def box27686_2_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram653_run0 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram653_right : Option (Grid 12) := box27686_2_gram653_rightRows.map Grid.ofRows
private theorem box27686_2_gram653_right_eq : splitChild? row27686Orientation.signs box27686_2_gram653_run0 0 0 3 7 (70909319857051) true = box27686_2_gram653_right := by decide +kernel

private def box27686_2_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram653_left.bind (run row27686Orientation.signs 14 0x84939840849384a098308430807387a3a073a3414031a37143717031))).map Grid.toRows)
private def box27686_2_gram654_run0 : Option (Grid 12) := box27686_2_gram654_run0Rows.map Grid.ofRows
private theorem box27686_2_gram654_run0_eq : (box27686_2_gram653_left.bind (run row27686Orientation.signs 14 0x84939840849384a098308430807387a3a073a3414031a37143717031)) = box27686_2_gram654_run0 := by decide +kernel

private theorem box27686_2_gram654_run : box27686_2_gram653_left.bind (run row27686Orientation.signs 14 0x84939840849384a098308430807387a3a073a3414031a37143717031) = box27686_2_gram654_run0 :=
  box27686_2_gram654_run0_eq

private def box27686_2_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram654_run0 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram654_left : Option (Grid 12) := box27686_2_gram654_leftRows.map Grid.ofRows
private theorem box27686_2_gram654_left_eq : splitChild? row27686Orientation.signs box27686_2_gram654_run0 0 0 1 7 (-73949891345038) false = box27686_2_gram654_left := by decide +kernel

private def box27686_2_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram654_run0 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram654_right : Option (Grid 12) := box27686_2_gram654_rightRows.map Grid.ofRows
private theorem box27686_2_gram654_right_eq : splitChild? row27686Orientation.signs box27686_2_gram654_run0 0 0 1 7 (-73949891345038) true = box27686_2_gram654_right := by decide +kernel

private def box27686_2_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram654_left.bind (run row27686Orientation.signs 10 0x913090a4a0848493a983a0739143a471a3714371))).map Grid.toRows)
private def box27686_2_gram655_run0 : Option (Grid 12) := box27686_2_gram655_run0Rows.map Grid.ofRows
private theorem box27686_2_gram655_run0_eq : (box27686_2_gram654_left.bind (run row27686Orientation.signs 10 0x913090a4a0848493a983a0739143a471a3714371)) = box27686_2_gram655_run0 := by decide +kernel

private theorem box27686_2_gram655_run : box27686_2_gram654_left.bind (run row27686Orientation.signs 10 0x913090a4a0848493a983a0739143a471a3714371) = box27686_2_gram655_run0 :=
  box27686_2_gram655_run0_eq

def box27686_2_gram655 : Tree 12 := .close 10 0x913090a4a0848493a983a0739143a471a3714371
private theorem box27686_2_gram655_checked : box27686_2_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram654_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram655_run (by decide +kernel)

private def box27686_2_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram654_right.bind (run row27686Orientation.signs 21 0xa1877184817487a1874184a081939173984084a7917487a384939783a073807387a1a471a37143718741))).map Grid.toRows)
private def box27686_2_gram656_run0 : Option (Grid 12) := box27686_2_gram656_run0Rows.map Grid.ofRows
private theorem box27686_2_gram656_run0_eq : (box27686_2_gram654_right.bind (run row27686Orientation.signs 21 0xa1877184817487a1874184a081939173984084a7917487a384939783a073807387a1a471a37143718741)) = box27686_2_gram656_run0 := by decide +kernel

private theorem box27686_2_gram656_run : box27686_2_gram654_right.bind (run row27686Orientation.signs 21 0xa1877184817487a1874184a081939173984084a7917487a384939783a073807387a1a471a37143718741) = box27686_2_gram656_run0 :=
  box27686_2_gram656_run0_eq

def box27686_2_gram656 : Tree 12 := .close 21 0xa1877184817487a1874184a081939173984084a7917487a384939783a073807387a1a471a37143718741
private theorem box27686_2_gram656_checked : box27686_2_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram654_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram656_run (by decide +kernel)

def box27686_2_gram654 : Tree 12 := .split 14 0x84939840849384a098308430807387a3a073a3414031a37143717031 1 7 (-73949891345038) box27686_2_gram655 box27686_2_gram656
private theorem box27686_2_gram654_checked : box27686_2_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram653_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram654_run box27686_2_gram654_left_eq box27686_2_gram654_right_eq box27686_2_gram655_checked box27686_2_gram656_checked

private def box27686_2_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram653_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_2_gram657_run0 : Option (Grid 12) := box27686_2_gram657_run0Rows.map Grid.ofRows
private theorem box27686_2_gram657_run0_eq : (box27686_2_gram653_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_2_gram657_run0 := by decide +kernel

private theorem box27686_2_gram657_run : box27686_2_gram653_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_2_gram657_run0 :=
  box27686_2_gram657_run0_eq

private def box27686_2_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram657_run0 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram657_left : Option (Grid 12) := box27686_2_gram657_leftRows.map Grid.ofRows
private theorem box27686_2_gram657_left_eq : splitChild? row27686Orientation.signs box27686_2_gram657_run0 0 0 1 7 (-73949891345038) false = box27686_2_gram657_left := by decide +kernel

private def box27686_2_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram657_run0 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram657_right : Option (Grid 12) := box27686_2_gram657_rightRows.map Grid.ofRows
private theorem box27686_2_gram657_right_eq : splitChild? row27686Orientation.signs box27686_2_gram657_run0 0 0 1 7 (-73949891345038) true = box27686_2_gram657_right := by decide +kernel

private def box27686_2_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram657_left.bind (run row27686Orientation.signs 16 0xa0848493807387a184a0984084a787a380a38493a073a471a371437187317031))).map Grid.toRows)
private def box27686_2_gram658_run0 : Option (Grid 12) := box27686_2_gram658_run0Rows.map Grid.ofRows
private theorem box27686_2_gram658_run0_eq : (box27686_2_gram657_left.bind (run row27686Orientation.signs 16 0xa0848493807387a184a0984084a787a380a38493a073a471a371437187317031)) = box27686_2_gram658_run0 := by decide +kernel

private theorem box27686_2_gram658_run : box27686_2_gram657_left.bind (run row27686Orientation.signs 16 0xa0848493807387a184a0984084a787a380a38493a073a471a371437187317031) = box27686_2_gram658_run0 :=
  box27686_2_gram658_run0_eq

def box27686_2_gram658 : Tree 12 := .close 16 0xa0848493807387a184a0984084a787a380a38493a073a471a371437187317031
private theorem box27686_2_gram658_checked : box27686_2_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram657_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram658_run (by decide +kernel)

private def box27686_2_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram657_right.bind (run row27686Orientation.signs 32 0xa084a083807370a287a1a34184a0a49080a4a08484938193a9838073984387a18471403198a084a08490a940984084a787a380a38493a273a073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram659_run0 : Option (Grid 12) := box27686_2_gram659_run0Rows.map Grid.ofRows
private theorem box27686_2_gram659_run0_eq : (box27686_2_gram657_right.bind (run row27686Orientation.signs 32 0xa084a083807370a287a1a34184a0a49080a4a08484938193a9838073984387a18471403198a084a08490a940984084a787a380a38493a273a073914387a1a471a37143717031)) = box27686_2_gram659_run0 := by decide +kernel

private def box27686_2_gram659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram659_run0.bind (run row27686Orientation.signs 3 0xa084a0838073))).map Grid.toRows)
private def box27686_2_gram659_run32 : Option (Grid 12) := box27686_2_gram659_run32Rows.map Grid.ofRows
private theorem box27686_2_gram659_run32_eq : (box27686_2_gram659_run0.bind (run row27686Orientation.signs 3 0xa084a0838073)) = box27686_2_gram659_run32 := by decide +kernel

private theorem box27686_2_gram659_run : box27686_2_gram657_right.bind (run row27686Orientation.signs 35 0xa084a083807370a287a1a34184a0a49080a4a08484938193a9838073984387a18471403198a084a08490a940984084a787a380a38493a273a073914387a1a471a37143717031) = box27686_2_gram659_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa084a083807370a287a1a34184a0a49080a4a08484938193a9838073984387a18471403198a084a08490a940984084a787a380a38493a273a073914387a1a471a37143717031 box27686_2_gram659_run0_eq (box27686_2_gram659_run32_eq)

def box27686_2_gram659 : Tree 12 := .close 35 0xa084a083807370a287a1a34184a0a49080a4a08484938193a9838073984387a18471403198a084a08490a940984084a787a380a38493a273a073914387a1a471a37143717031
private theorem box27686_2_gram659_checked : box27686_2_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram657_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram659_run (by decide +kernel)

def box27686_2_gram657 : Tree 12 := .split 2 0x40314371 1 7 (-73949891345038) box27686_2_gram658 box27686_2_gram659
private theorem box27686_2_gram657_checked : box27686_2_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram653_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram657_run box27686_2_gram657_left_eq box27686_2_gram657_right_eq box27686_2_gram658_checked box27686_2_gram659_checked

def box27686_2_gram653 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (70909319857051) box27686_2_gram654 box27686_2_gram657
private theorem box27686_2_gram653_checked : box27686_2_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram652_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram653_run box27686_2_gram653_left_eq box27686_2_gram653_right_eq box27686_2_gram654_checked box27686_2_gram657_checked

private def box27686_2_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram652_right.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_2_gram660_run0 : Option (Grid 12) := box27686_2_gram660_run0Rows.map Grid.ofRows
private theorem box27686_2_gram660_run0_eq : (box27686_2_gram652_right.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_2_gram660_run0 := by decide +kernel

private theorem box27686_2_gram660_run : box27686_2_gram652_right.bind (run row27686Orientation.signs 1 0x61a5) = box27686_2_gram660_run0 :=
  box27686_2_gram660_run0_eq

private def box27686_2_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram660_run0 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram660_left : Option (Grid 12) := box27686_2_gram660_leftRows.map Grid.ofRows
private theorem box27686_2_gram660_left_eq : splitChild? row27686Orientation.signs box27686_2_gram660_run0 0 0 3 7 (70909319857051) false = box27686_2_gram660_left := by decide +kernel

private def box27686_2_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram660_run0 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram660_right : Option (Grid 12) := box27686_2_gram660_rightRows.map Grid.ofRows
private theorem box27686_2_gram660_right_eq : splitChild? row27686Orientation.signs box27686_2_gram660_run0 0 0 3 7 (70909319857051) true = box27686_2_gram660_right := by decide +kernel

private theorem box27686_2_gram661_run : box27686_2_gram660_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram660_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram660_left

private def box27686_2_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram660_left 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram661_left : Option (Grid 12) := box27686_2_gram661_leftRows.map Grid.ofRows
private theorem box27686_2_gram661_left_eq : splitChild? row27686Orientation.signs box27686_2_gram660_left 0 0 1 7 (-73949891345038) false = box27686_2_gram661_left := by decide +kernel

private def box27686_2_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram660_left 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram661_right : Option (Grid 12) := box27686_2_gram661_rightRows.map Grid.ofRows
private theorem box27686_2_gram661_right_eq : splitChild? row27686Orientation.signs box27686_2_gram660_left 0 0 1 7 (-73949891345038) true = box27686_2_gram661_right := by decide +kernel

private def box27686_2_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram661_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b7a8b2a882a752b6b265b2a3b573ba92b792ba3252b6b265b573b79252b6b265b573b792b76252b6b265b2a3b573b781b398b793b19398409740b39884a7874192a0a490a940984084a790a3819380738741a490a9409840914084a792a390a3879384938193a9839783987382738073a94098409740914084a787a380a38493a2735273a0735371a051a341403132705073914375a1a471437197317031))).map Grid.toRows)
private def box27686_2_gram662_run0 : Option (Grid 12) := box27686_2_gram662_run0Rows.map Grid.ofRows
private theorem box27686_2_gram662_run0_eq : (box27686_2_gram661_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b7a8b2a882a752b6b265b2a3b573ba92b792ba3252b6b265b573b79252b6b265b573b792b76252b6b265b2a3b573b781b398b793b19398409740b39884a7874192a0a490a940984084a790a3819380738741a490a9409840914084a792a390a3879384938193a9839783987382738073a94098409740914084a787a380a38493a2735273a0735371a051a341403132705073914375a1a471437197317031)) = box27686_2_gram662_run0 := by decide +kernel

private def box27686_2_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram662_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b7a8b2a882a752b6b265b2a3b573ba92b792ba3252b6b265b573b79252b6b265b573b792b76252b6b265b2a3b573b781b398b793b19398409740b39884a7874192a0a490a940984084a790a3819380738741a490a9409840914084a792a3))).map Grid.toRows)
private def box27686_2_gram662_run32 : Option (Grid 12) := box27686_2_gram662_run32Rows.map Grid.ofRows
private theorem box27686_2_gram662_run32_eq : (box27686_2_gram662_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b7a8b2a882a752b6b265b2a3b573ba92b792ba3252b6b265b573b79252b6b265b573b792b76252b6b265b2a3b573b781b398b793b19398409740b39884a7874192a0a490a940984084a790a3819380738741a490a9409840914084a792a3)) = box27686_2_gram662_run32 := by decide +kernel

private def box27686_2_gram662_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram662_run32.bind (run row27686Orientation.signs 21 0xb265b573b273b753b792b562b7a8b2a882a752b6b265b2a3b573ba92b792ba3252b6b265b573b79252b6))).map Grid.toRows)
private def box27686_2_gram662_run64 : Option (Grid 12) := box27686_2_gram662_run64Rows.map Grid.ofRows
private theorem box27686_2_gram662_run64_eq : (box27686_2_gram662_run32.bind (run row27686Orientation.signs 21 0xb265b573b273b753b792b562b7a8b2a882a752b6b265b2a3b573ba92b792ba3252b6b265b573b79252b6)) = box27686_2_gram662_run64 := by decide +kernel

private theorem box27686_2_gram662_run : box27686_2_gram661_left.bind (run row27686Orientation.signs 85 0xb265b573b273b753b792b562b7a8b2a882a752b6b265b2a3b573ba92b792ba3252b6b265b573b79252b6b265b573b792b76252b6b265b2a3b573b781b398b793b19398409740b39884a7874192a0a490a940984084a790a3819380738741a490a9409840914084a792a390a3879384938193a9839783987382738073a94098409740914084a787a380a38493a2735273a0735371a051a341403132705073914375a1a471437197317031) = box27686_2_gram662_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0xb265b573b273b753b792b562b7a8b2a882a752b6b265b2a3b573ba92b792ba3252b6b265b573b79252b6b265b573b792b76252b6b265b2a3b573b781b398b793b19398409740b39884a7874192a0a490a940984084a790a3819380738741a490a9409840914084a792a390a3879384938193a9839783987382738073a94098409740914084a787a380a38493a2735273a0735371a051a341403132705073914375a1a471437197317031 box27686_2_gram662_run0_eq (run_from_eq row27686Orientation.signs 32 21 0xb265b573b273b753b792b562b7a8b2a882a752b6b265b2a3b573ba92b792ba3252b6b265b573b79252b6b265b573b792b76252b6b265b2a3b573b781b398b793b19398409740b39884a7874192a0a490a940984084a790a3819380738741a490a9409840914084a792a3 box27686_2_gram662_run32_eq (box27686_2_gram662_run64_eq))

def box27686_2_gram662 : Tree 12 := .close 85 0xb265b573b273b753b792b562b7a8b2a882a752b6b265b2a3b573ba92b792ba3252b6b265b573b79252b6b265b573b792b76252b6b265b2a3b573b781b398b793b19398409740b39884a7874192a0a490a940984084a790a3819380738741a490a9409840914084a792a390a3879384938193a9839783987382738073a94098409740914084a787a380a38493a2735273a0735371a051a341403132705073914375a1a471437197317031
private theorem box27686_2_gram662_checked : box27686_2_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram661_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram662_run (by decide +kernel)

private def box27686_2_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram661_right.bind (run row27686Orientation.signs 14 0x637276a2a2732173a0735371a34140313270507375a1a47143717031))).map Grid.toRows)
private def box27686_2_gram663_run0 : Option (Grid 12) := box27686_2_gram663_run0Rows.map Grid.ofRows
private theorem box27686_2_gram663_run0_eq : (box27686_2_gram661_right.bind (run row27686Orientation.signs 14 0x637276a2a2732173a0735371a34140313270507375a1a47143717031)) = box27686_2_gram663_run0 := by decide +kernel

private theorem box27686_2_gram663_run : box27686_2_gram661_right.bind (run row27686Orientation.signs 14 0x637276a2a2732173a0735371a34140313270507375a1a47143717031) = box27686_2_gram663_run0 :=
  box27686_2_gram663_run0_eq

private def box27686_2_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram663_run0 0 0 1 10 (145072879883514) false).map Grid.toRows)
private def box27686_2_gram663_left : Option (Grid 12) := box27686_2_gram663_leftRows.map Grid.ofRows
private theorem box27686_2_gram663_left_eq : splitChild? row27686Orientation.signs box27686_2_gram663_run0 0 0 1 10 (145072879883514) false = box27686_2_gram663_left := by decide +kernel

private def box27686_2_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram663_run0 0 0 1 10 (145072879883514) true).map Grid.toRows)
private def box27686_2_gram663_right : Option (Grid 12) := box27686_2_gram663_rightRows.map Grid.ofRows
private theorem box27686_2_gram663_right_eq : splitChild? row27686Orientation.signs box27686_2_gram663_run0 0 0 1 10 (145072879883514) true = box27686_2_gram663_right := by decide +kernel

private def box27686_2_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram663_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b2a3b193b573a273b792ba32a341a62192a0a490a94097409140b39843a761a5b794917498a390a3a9839783a273a65363525371a34198a0a94087a380a3527375a1a471a371a051a341))).map Grid.toRows)
private def box27686_2_gram664_run0 : Option (Grid 12) := box27686_2_gram664_run0Rows.map Grid.ofRows
private theorem box27686_2_gram664_run0_eq : (box27686_2_gram663_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b2a3b193b573a273b792ba32a341a62192a0a490a94097409140b39843a761a5b794917498a390a3a9839783a273a65363525371a34198a0a94087a380a3527375a1a471a371a051a341)) = box27686_2_gram664_run0 := by decide +kernel

private def box27686_2_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram664_run0.bind (run row27686Orientation.signs 9 0x21b6b1a561a5ba65b2a3b193b573a273b792))).map Grid.toRows)
private def box27686_2_gram664_run32 : Option (Grid 12) := box27686_2_gram664_run32Rows.map Grid.ofRows
private theorem box27686_2_gram664_run32_eq : (box27686_2_gram664_run0.bind (run row27686Orientation.signs 9 0x21b6b1a561a5ba65b2a3b193b573a273b792)) = box27686_2_gram664_run32 := by decide +kernel

private theorem box27686_2_gram664_run : box27686_2_gram663_left.bind (run row27686Orientation.signs 41 0x21b6b1a561a5ba65b2a3b193b573a273b792ba32a341a62192a0a490a94097409140b39843a761a5b794917498a390a3a9839783a273a65363525371a34198a0a94087a380a3527375a1a471a371a051a341) = box27686_2_gram664_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x21b6b1a561a5ba65b2a3b193b573a273b792ba32a341a62192a0a490a94097409140b39843a761a5b794917498a390a3a9839783a273a65363525371a34198a0a94087a380a3527375a1a471a371a051a341 box27686_2_gram664_run0_eq (box27686_2_gram664_run32_eq)

def box27686_2_gram664 : Tree 12 := .close 41 0x21b6b1a561a5ba65b2a3b193b573a273b792ba32a341a62192a0a490a94097409140b39843a761a5b794917498a390a3a9839783a273a65363525371a34198a0a94087a380a3527375a1a471a371a051a341
private theorem box27686_2_gram664_checked : box27686_2_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram663_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram664_run (by decide +kernel)

private def box27686_2_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram663_right.bind (run row27686Orientation.signs 32 0x98b6967598a3a983987396719571a341862176219840974043a761a597a387a3827321738073765391436352a3414031a62132a0a94084a743a721a761a5a67587a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_2_gram665_run0 : Option (Grid 12) := box27686_2_gram665_run0Rows.map Grid.ofRows
private theorem box27686_2_gram665_run0_eq : (box27686_2_gram663_right.bind (run row27686Orientation.signs 32 0x98b6967598a3a983987396719571a341862176219840974043a761a597a387a3827321738073765391436352a3414031a62132a0a94084a743a721a761a5a67587a3a2735273a07375a1a471a051a341)) = box27686_2_gram665_run0 := by decide +kernel

private def box27686_2_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram665_run0.bind (run row27686Orientation.signs 8 0x98b6967598a3a983987396719571a341))).map Grid.toRows)
private def box27686_2_gram665_run32 : Option (Grid 12) := box27686_2_gram665_run32Rows.map Grid.ofRows
private theorem box27686_2_gram665_run32_eq : (box27686_2_gram665_run0.bind (run row27686Orientation.signs 8 0x98b6967598a3a983987396719571a341)) = box27686_2_gram665_run32 := by decide +kernel

private theorem box27686_2_gram665_run : box27686_2_gram663_right.bind (run row27686Orientation.signs 40 0x98b6967598a3a983987396719571a341862176219840974043a761a597a387a3827321738073765391436352a3414031a62132a0a94084a743a721a761a5a67587a3a2735273a07375a1a471a051a341) = box27686_2_gram665_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b6967598a3a983987396719571a341862176219840974043a761a597a387a3827321738073765391436352a3414031a62132a0a94084a743a721a761a5a67587a3a2735273a07375a1a471a051a341 box27686_2_gram665_run0_eq (box27686_2_gram665_run32_eq)

def box27686_2_gram665 : Tree 12 := .close 40 0x98b6967598a3a983987396719571a341862176219840974043a761a597a387a3827321738073765391436352a3414031a62132a0a94084a743a721a761a5a67587a3a2735273a07375a1a471a051a341
private theorem box27686_2_gram665_checked : box27686_2_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram663_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram665_run (by decide +kernel)

def box27686_2_gram663 : Tree 12 := .split 14 0x637276a2a2732173a0735371a34140313270507375a1a47143717031 1 10 (145072879883514) box27686_2_gram664 box27686_2_gram665
private theorem box27686_2_gram663_checked : box27686_2_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram661_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram663_run box27686_2_gram663_left_eq box27686_2_gram663_right_eq box27686_2_gram664_checked box27686_2_gram665_checked

def box27686_2_gram661 : Tree 12 := .split 0 0x0 1 7 (-73949891345038) box27686_2_gram662 box27686_2_gram663
private theorem box27686_2_gram661_checked : box27686_2_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram660_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram661_run box27686_2_gram661_left_eq box27686_2_gram661_right_eq box27686_2_gram662_checked box27686_2_gram663_checked

private def box27686_2_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram660_right.bind (run row27686Orientation.signs 3 0xa05150737031))).map Grid.toRows)
private def box27686_2_gram666_run0 : Option (Grid 12) := box27686_2_gram666_run0Rows.map Grid.ofRows
private theorem box27686_2_gram666_run0_eq : (box27686_2_gram660_right.bind (run row27686Orientation.signs 3 0xa05150737031)) = box27686_2_gram666_run0 := by decide +kernel

private theorem box27686_2_gram666_run : box27686_2_gram660_right.bind (run row27686Orientation.signs 3 0xa05150737031) = box27686_2_gram666_run0 :=
  box27686_2_gram666_run0_eq

private def box27686_2_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram666_run0 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram666_left : Option (Grid 12) := box27686_2_gram666_leftRows.map Grid.ofRows
private theorem box27686_2_gram666_left_eq : splitChild? row27686Orientation.signs box27686_2_gram666_run0 0 0 1 7 (-73949891345038) false = box27686_2_gram666_left := by decide +kernel

private def box27686_2_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram666_run0 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram666_right : Option (Grid 12) := box27686_2_gram666_rightRows.map Grid.ofRows
private theorem box27686_2_gram666_right_eq : splitChild? row27686Orientation.signs box27686_2_gram666_run0 0 0 1 7 (-73949891345038) true = box27686_2_gram666_right := by decide +kernel

private def box27686_2_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram666_left.bind (run row27686Orientation.signs 32 0x98b696a5a6218621984096b882a761a58741a621862184a082a0984061a580a48073a621954084a782a787a38193a983a2732173a0738741503132709840a3758493547153717051a3415431403198a084a0a940984084a787a38493a07380735073914375a1a471a3714371327175317031))).map Grid.toRows)
private def box27686_2_gram667_run0 : Option (Grid 12) := box27686_2_gram667_run0Rows.map Grid.ofRows
private theorem box27686_2_gram667_run0_eq : (box27686_2_gram666_left.bind (run row27686Orientation.signs 32 0x98b696a5a6218621984096b882a761a58741a621862184a082a0984061a580a48073a621954084a782a787a38193a983a2732173a0738741503132709840a3758493547153717051a3415431403198a084a0a940984084a787a38493a07380735073914375a1a471a3714371327175317031)) = box27686_2_gram667_run0 := by decide +kernel

private def box27686_2_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram667_run0.bind (run row27686Orientation.signs 25 0x98b696a5a6218621984096b882a761a58741a621862184a082a0984061a580a48073a621954084a782a787a38193a983a273))).map Grid.toRows)
private def box27686_2_gram667_run32 : Option (Grid 12) := box27686_2_gram667_run32Rows.map Grid.ofRows
private theorem box27686_2_gram667_run32_eq : (box27686_2_gram667_run0.bind (run row27686Orientation.signs 25 0x98b696a5a6218621984096b882a761a58741a621862184a082a0984061a580a48073a621954084a782a787a38193a983a273)) = box27686_2_gram667_run32 := by decide +kernel

private theorem box27686_2_gram667_run : box27686_2_gram666_left.bind (run row27686Orientation.signs 57 0x98b696a5a6218621984096b882a761a58741a621862184a082a0984061a580a48073a621954084a782a787a38193a983a2732173a0738741503132709840a3758493547153717051a3415431403198a084a0a940984084a787a38493a07380735073914375a1a471a3714371327175317031) = box27686_2_gram667_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x98b696a5a6218621984096b882a761a58741a621862184a082a0984061a580a48073a621954084a782a787a38193a983a2732173a0738741503132709840a3758493547153717051a3415431403198a084a0a940984084a787a38493a07380735073914375a1a471a3714371327175317031 box27686_2_gram667_run0_eq (box27686_2_gram667_run32_eq)

def box27686_2_gram667 : Tree 12 := .close 57 0x98b696a5a6218621984096b882a761a58741a621862184a082a0984061a580a48073a621954084a782a787a38193a983a2732173a0738741503132709840a3758493547153717051a3415431403198a084a0a940984084a787a38493a07380735073914375a1a471a3714371327175317031
private theorem box27686_2_gram667_checked : box27686_2_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram666_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram667_run (by decide +kernel)

private def box27686_2_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram666_right.bind (run row27686Orientation.signs 12 0x849398404031327084a7a073807387a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram668_run0 : Option (Grid 12) := box27686_2_gram668_run0Rows.map Grid.ofRows
private theorem box27686_2_gram668_run0_eq : (box27686_2_gram666_right.bind (run row27686Orientation.signs 12 0x849398404031327084a7a073807387a1a471a37143717031)) = box27686_2_gram668_run0 := by decide +kernel

private theorem box27686_2_gram668_run : box27686_2_gram666_right.bind (run row27686Orientation.signs 12 0x849398404031327084a7a073807387a1a471a37143717031) = box27686_2_gram668_run0 :=
  box27686_2_gram668_run0_eq

private def box27686_2_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram668_run0 0 0 1 10 (145072879883514) false).map Grid.toRows)
private def box27686_2_gram668_left : Option (Grid 12) := box27686_2_gram668_leftRows.map Grid.ofRows
private theorem box27686_2_gram668_left_eq : splitChild? row27686Orientation.signs box27686_2_gram668_run0 0 0 1 10 (145072879883514) false = box27686_2_gram668_left := by decide +kernel

private def box27686_2_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram668_run0 0 0 1 10 (145072879883514) true).map Grid.toRows)
private def box27686_2_gram668_right : Option (Grid 12) := box27686_2_gram668_rightRows.map Grid.ofRows
private theorem box27686_2_gram668_right_eq : splitChild? row27686Orientation.signs box27686_2_gram668_run0 0 0 1 10 (145072879883514) true = box27686_2_gram668_right := by decide +kernel

private def box27686_2_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram668_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b7929740b398b79498a392a3a9839783a2735273a34192a0a940984084a743a787a380a375a1a471a371a051))).map Grid.toRows)
private def box27686_2_gram669_run0 : Option (Grid 12) := box27686_2_gram669_run0Rows.map Grid.ofRows
private theorem box27686_2_gram669_run0_eq : (box27686_2_gram668_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b7929740b398b79498a392a3a9839783a2735273a34192a0a940984084a743a787a380a375a1a471a371a051)) = box27686_2_gram669_run0 := by decide +kernel

private theorem box27686_2_gram669_run : box27686_2_gram668_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b573b7929740b398b79498a392a3a9839783a2735273a34192a0a940984084a743a787a380a375a1a471a371a051) = box27686_2_gram669_run0 :=
  box27686_2_gram669_run0_eq

def box27686_2_gram669 : Tree 12 := .close 25 0x52b6b2a3b573b7929740b398b79498a392a3a9839783a2735273a34192a0a940984084a743a787a380a375a1a471a371a051
private theorem box27686_2_gram669_checked : box27686_2_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram668_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram669_run (by decide +kernel)

private def box27686_2_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram668_right.bind (run row27686Orientation.signs 32 0x98b696759783954395718621762198409740213084a743a782a732a761a597a387a382a38493a273827380739143904376a254715371a34154314031a62132a0a940213043a732a761a5a67587a3a27375a1a471a051a341))).map Grid.toRows)
private def box27686_2_gram670_run0 : Option (Grid 12) := box27686_2_gram670_run0Rows.map Grid.ofRows
private theorem box27686_2_gram670_run0_eq : (box27686_2_gram668_right.bind (run row27686Orientation.signs 32 0x98b696759783954395718621762198409740213084a743a782a732a761a597a387a382a38493a273827380739143904376a254715371a34154314031a62132a0a940213043a732a761a5a67587a3a27375a1a471a051a341)) = box27686_2_gram670_run0 := by decide +kernel

private def box27686_2_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram670_run0.bind (run row27686Orientation.signs 12 0x98b696759783954395718621762198409740213084a743a7))).map Grid.toRows)
private def box27686_2_gram670_run32 : Option (Grid 12) := box27686_2_gram670_run32Rows.map Grid.ofRows
private theorem box27686_2_gram670_run32_eq : (box27686_2_gram670_run0.bind (run row27686Orientation.signs 12 0x98b696759783954395718621762198409740213084a743a7)) = box27686_2_gram670_run32 := by decide +kernel

private theorem box27686_2_gram670_run : box27686_2_gram668_right.bind (run row27686Orientation.signs 44 0x98b696759783954395718621762198409740213084a743a782a732a761a597a387a382a38493a273827380739143904376a254715371a34154314031a62132a0a940213043a732a761a5a67587a3a27375a1a471a051a341) = box27686_2_gram670_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b696759783954395718621762198409740213084a743a782a732a761a597a387a382a38493a273827380739143904376a254715371a34154314031a62132a0a940213043a732a761a5a67587a3a27375a1a471a051a341 box27686_2_gram670_run0_eq (box27686_2_gram670_run32_eq)

def box27686_2_gram670 : Tree 12 := .close 44 0x98b696759783954395718621762198409740213084a743a782a732a761a597a387a382a38493a273827380739143904376a254715371a34154314031a62132a0a940213043a732a761a5a67587a3a27375a1a471a051a341
private theorem box27686_2_gram670_checked : box27686_2_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram668_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram670_run (by decide +kernel)

def box27686_2_gram668 : Tree 12 := .split 12 0x849398404031327084a7a073807387a1a471a37143717031 1 10 (145072879883514) box27686_2_gram669 box27686_2_gram670
private theorem box27686_2_gram668_checked : box27686_2_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram666_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram668_run box27686_2_gram668_left_eq box27686_2_gram668_right_eq box27686_2_gram669_checked box27686_2_gram670_checked

def box27686_2_gram666 : Tree 12 := .split 3 0xa05150737031 1 7 (-73949891345038) box27686_2_gram667 box27686_2_gram668
private theorem box27686_2_gram666_checked : box27686_2_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram660_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram666_run box27686_2_gram666_left_eq box27686_2_gram666_right_eq box27686_2_gram667_checked box27686_2_gram668_checked

def box27686_2_gram660 : Tree 12 := .split 1 0x61a5 3 7 (70909319857051) box27686_2_gram661 box27686_2_gram666
private theorem box27686_2_gram660_checked : box27686_2_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram652_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram660_run box27686_2_gram660_left_eq box27686_2_gram660_right_eq box27686_2_gram661_checked box27686_2_gram666_checked

def box27686_2_gram652 : Tree 12 := .split 7 0x92304351a9419541a47154717031 1 10 (133219048460435) box27686_2_gram653 box27686_2_gram660
private theorem box27686_2_gram652_checked : box27686_2_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram644_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram652_run box27686_2_gram652_left_eq box27686_2_gram652_right_eq box27686_2_gram653_checked box27686_2_gram660_checked

def box27686_2_gram644 : Tree 12 := .split 0 0x0 1 7 (-85803722768117) box27686_2_gram645 box27686_2_gram652
theorem box27686_2_gram644_checked : box27686_2_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram643_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram644_run box27686_2_gram644_left_eq box27686_2_gram644_right_eq box27686_2_gram645_checked box27686_2_gram652_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
