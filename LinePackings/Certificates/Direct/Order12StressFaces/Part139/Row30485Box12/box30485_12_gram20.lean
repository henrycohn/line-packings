module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box12.Bounds

/-! # Gram checks for row 30485 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30485_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram0_right.bind (run row30485Orientation.signs 5 0x508676a565a454615061))).map Grid.toRows)
private def box30485_12_gram20_run0 : Option (Grid 12) := box30485_12_gram20_run0Rows.map Grid.ofRows
private theorem box30485_12_gram20_run0_eq : (box30485_12_gram0_right.bind (run row30485Orientation.signs 5 0x508676a565a454615061)) = box30485_12_gram20_run0 := by decide +kernel

private theorem box30485_12_gram20_run : box30485_12_gram0_right.bind (run row30485Orientation.signs 5 0x508676a565a454615061) = box30485_12_gram20_run0 :=
  box30485_12_gram20_run0_eq

private def box30485_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram20_run0 0 0 4 5 (80605558756888) false).map Grid.toRows)
private def box30485_12_gram20_left : Option (Grid 12) := box30485_12_gram20_leftRows.map Grid.ofRows
private theorem box30485_12_gram20_left_eq : splitChild? row30485Orientation.signs box30485_12_gram20_run0 0 0 4 5 (80605558756888) false = box30485_12_gram20_left := by decide +kernel

private def box30485_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram20_run0 0 0 4 5 (80605558756888) true).map Grid.toRows)
private def box30485_12_gram20_right : Option (Grid 12) := box30485_12_gram20_rightRows.map Grid.ofRows
private theorem box30485_12_gram20_right_eq : splitChild? row30485Orientation.signs box30485_12_gram20_run0 0 0 4 5 (80605558756888) true = box30485_12_gram20_right := by decide +kernel

private theorem box30485_12_gram21_run : box30485_12_gram20_left.bind (run row30485Orientation.signs 0 0x0) = box30485_12_gram20_left :=
  run_from_zero row30485Orientation.signs 0 box30485_12_gram20_left

private def box30485_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram20_left 0 0 4 5 (53596860120673) false).map Grid.toRows)
private def box30485_12_gram21_left : Option (Grid 12) := box30485_12_gram21_leftRows.map Grid.ofRows
private theorem box30485_12_gram21_left_eq : splitChild? row30485Orientation.signs box30485_12_gram20_left 0 0 4 5 (53596860120673) false = box30485_12_gram21_left := by decide +kernel

private def box30485_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram20_left 0 0 4 5 (53596860120673) true).map Grid.toRows)
private def box30485_12_gram21_right : Option (Grid 12) := box30485_12_gram21_rightRows.map Grid.ofRows
private theorem box30485_12_gram21_right_eq : splitChild? row30485Orientation.signs box30485_12_gram20_left 0 0 4 5 (53596860120673) true = box30485_12_gram21_right := by decide +kernel

private def box30485_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram21_left.bind (run row30485Orientation.signs 11 0x965292b59274925495ba95b6b26565a49574a5649654))).map Grid.toRows)
private def box30485_12_gram22_run0 : Option (Grid 12) := box30485_12_gram22_run0Rows.map Grid.ofRows
private theorem box30485_12_gram22_run0_eq : (box30485_12_gram21_left.bind (run row30485Orientation.signs 11 0x965292b59274925495ba95b6b26565a49574a5649654)) = box30485_12_gram22_run0 := by decide +kernel

private theorem box30485_12_gram22_run : box30485_12_gram21_left.bind (run row30485Orientation.signs 11 0x965292b59274925495ba95b6b26565a49574a5649654) = box30485_12_gram22_run0 :=
  box30485_12_gram22_run0_eq

private def box30485_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram22_run0 0 0 5 6 (135050370801726) false).map Grid.toRows)
private def box30485_12_gram22_left : Option (Grid 12) := box30485_12_gram22_leftRows.map Grid.ofRows
private theorem box30485_12_gram22_left_eq : splitChild? row30485Orientation.signs box30485_12_gram22_run0 0 0 5 6 (135050370801726) false = box30485_12_gram22_left := by decide +kernel

private def box30485_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram22_run0 0 0 5 6 (135050370801726) true).map Grid.toRows)
private def box30485_12_gram22_right : Option (Grid 12) := box30485_12_gram22_rightRows.map Grid.ofRows
private theorem box30485_12_gram22_right_eq : splitChild? row30485Orientation.signs box30485_12_gram22_run0 0 0 5 6 (135050370801726) true = box30485_12_gram22_right := by decide +kernel

private def box30485_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram22_left.bind (run row30485Orientation.signs 29 0x92b696b596a495749274a9b295b27492754292baa2b9b2a9a29795b692b642a696b59274a9647492965292baa2b9b2a9a29795b692b696b5b265))).map Grid.toRows)
private def box30485_12_gram23_run0 : Option (Grid 12) := box30485_12_gram23_run0Rows.map Grid.ofRows
private theorem box30485_12_gram23_run0_eq : (box30485_12_gram22_left.bind (run row30485Orientation.signs 29 0x92b696b596a495749274a9b295b27492754292baa2b9b2a9a29795b692b642a696b59274a9647492965292baa2b9b2a9a29795b692b696b5b265)) = box30485_12_gram23_run0 := by decide +kernel

private theorem box30485_12_gram23_run : box30485_12_gram22_left.bind (run row30485Orientation.signs 29 0x92b696b596a495749274a9b295b27492754292baa2b9b2a9a29795b692b642a696b59274a9647492965292baa2b9b2a9a29795b692b696b5b265) = box30485_12_gram23_run0 :=
  box30485_12_gram23_run0_eq

def box30485_12_gram23 : Tree 12 := .close 29 0x92b696b596a495749274a9b295b27492754292baa2b9b2a9a29795b692b642a696b59274a9647492965292baa2b9b2a9a29795b692b696b5b265
private theorem box30485_12_gram23_checked : box30485_12_gram23.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box30485_12_gram23_run (by decide +kernel)

private def box30485_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram22_right.bind (run row30485Orientation.signs 3 0x608560525061))).map Grid.toRows)
private def box30485_12_gram24_run0 : Option (Grid 12) := box30485_12_gram24_run0Rows.map Grid.ofRows
private theorem box30485_12_gram24_run0_eq : (box30485_12_gram22_right.bind (run row30485Orientation.signs 3 0x608560525061)) = box30485_12_gram24_run0 := by decide +kernel

private theorem box30485_12_gram24_run : box30485_12_gram22_right.bind (run row30485Orientation.signs 3 0x608560525061) = box30485_12_gram24_run0 :=
  box30485_12_gram24_run0_eq

def box30485_12_gram24 : Tree 12 := .close 3 0x608560525061
private theorem box30485_12_gram24_checked : box30485_12_gram24.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box30485_12_gram24_run (by decide +kernel)

def box30485_12_gram22 : Tree 12 := .split 11 0x965292b59274925495ba95b6b26565a49574a5649654 5 6 (135050370801726) box30485_12_gram23 box30485_12_gram24
private theorem box30485_12_gram22_checked : box30485_12_gram22.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box30485_12_gram22_run box30485_12_gram22_left_eq box30485_12_gram22_right_eq box30485_12_gram23_checked box30485_12_gram24_checked

private def box30485_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram21_right.bind (run row30485Orientation.signs 32 0xb2a971a9b497a29792749174b74250425041712092ba705440727562b05276502150b49742a6a2b4b7425041b4974072b742b2a9b49742a6a2b492747054b742b49742a6a2b4b742b497a29792b642a6a2b4b742b2a9b49742a6a2b4b742b2a9b497b742b497a297b742b49792b691a4a154b762b452b2a9a29792b621b6b7a5b26565a49274a5649654925491544051))).map Grid.toRows)
private def box30485_12_gram25_run0 : Option (Grid 12) := box30485_12_gram25_run0Rows.map Grid.ofRows
private theorem box30485_12_gram25_run0_eq : (box30485_12_gram21_right.bind (run row30485Orientation.signs 32 0xb2a971a9b497a29792749174b74250425041712092ba705440727562b05276502150b49742a6a2b4b7425041b4974072b742b2a9b49742a6a2b492747054b742b49742a6a2b4b742b497a29792b642a6a2b4b742b2a9b49742a6a2b4b742b2a9b497b742b497a297b742b49792b691a4a154b762b452b2a9a29792b621b6b7a5b26565a49274a5649654925491544051)) = box30485_12_gram25_run0 := by decide +kernel

private def box30485_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram25_run0.bind (run row30485Orientation.signs 32 0xb2a971a9b497a29792749174b74250425041712092ba705440727562b05276502150b49742a6a2b4b7425041b4974072b742b2a9b49742a6a2b492747054b742b49742a6a2b4b742b497a29792b642a6))).map Grid.toRows)
private def box30485_12_gram25_run32 : Option (Grid 12) := box30485_12_gram25_run32Rows.map Grid.ofRows
private theorem box30485_12_gram25_run32_eq : (box30485_12_gram25_run0.bind (run row30485Orientation.signs 32 0xb2a971a9b497a29792749174b74250425041712092ba705440727562b05276502150b49742a6a2b4b7425041b4974072b742b2a9b49742a6a2b492747054b742b49742a6a2b4b742b497a29792b642a6)) = box30485_12_gram25_run32 := by decide +kernel

private def box30485_12_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram25_run32.bind (run row30485Orientation.signs 8 0xb2a971a9b497a29792749174b7425042))).map Grid.toRows)
private def box30485_12_gram25_run64 : Option (Grid 12) := box30485_12_gram25_run64Rows.map Grid.ofRows
private theorem box30485_12_gram25_run64_eq : (box30485_12_gram25_run32.bind (run row30485Orientation.signs 8 0xb2a971a9b497a29792749174b7425042)) = box30485_12_gram25_run64 := by decide +kernel

private theorem box30485_12_gram25_run : box30485_12_gram21_right.bind (run row30485Orientation.signs 72 0xb2a971a9b497a29792749174b74250425041712092ba705440727562b05276502150b49742a6a2b4b7425041b4974072b742b2a9b49742a6a2b492747054b742b49742a6a2b4b742b497a29792b642a6a2b4b742b2a9b49742a6a2b4b742b2a9b497b742b497a297b742b49792b691a4a154b762b452b2a9a29792b621b6b7a5b26565a49274a5649654925491544051) = box30485_12_gram25_run64 :=
  run_from_eq row30485Orientation.signs 32 40 0xb2a971a9b497a29792749174b74250425041712092ba705440727562b05276502150b49742a6a2b4b7425041b4974072b742b2a9b49742a6a2b492747054b742b49742a6a2b4b742b497a29792b642a6a2b4b742b2a9b49742a6a2b4b742b2a9b497b742b497a297b742b49792b691a4a154b762b452b2a9a29792b621b6b7a5b26565a49274a5649654925491544051 box30485_12_gram25_run0_eq (run_from_eq row30485Orientation.signs 32 8 0xb2a971a9b497a29792749174b74250425041712092ba705440727562b05276502150b49742a6a2b4b7425041b4974072b742b2a9b49742a6a2b492747054b742b49742a6a2b4b742b497a29792b642a6 box30485_12_gram25_run32_eq (box30485_12_gram25_run64_eq))

private def box30485_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram25_run64 0 0 5 6 (128170570818548) false).map Grid.toRows)
private def box30485_12_gram25_left : Option (Grid 12) := box30485_12_gram25_leftRows.map Grid.ofRows
private theorem box30485_12_gram25_left_eq : splitChild? row30485Orientation.signs box30485_12_gram25_run64 0 0 5 6 (128170570818548) false = box30485_12_gram25_left := by decide +kernel

private def box30485_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram25_run64 0 0 5 6 (128170570818548) true).map Grid.toRows)
private def box30485_12_gram25_right : Option (Grid 12) := box30485_12_gram25_rightRows.map Grid.ofRows
private theorem box30485_12_gram25_right_eq : splitChild? row30485Orientation.signs box30485_12_gram25_run64 0 0 5 6 (128170570818548) true = box30485_12_gram25_right := by decide +kernel

private def box30485_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram25_left.bind (run row30485Orientation.signs 30 0xb4a9a9b7b4a7ba97b7a4b794b4a2ba92b742745175417120a2b9b2a9b497a29792b642a6b265216596b4a2b4715470547562b7424051b46076502150))).map Grid.toRows)
private def box30485_12_gram26_run0 : Option (Grid 12) := box30485_12_gram26_run0Rows.map Grid.ofRows
private theorem box30485_12_gram26_run0_eq : (box30485_12_gram25_left.bind (run row30485Orientation.signs 30 0xb4a9a9b7b4a7ba97b7a4b794b4a2ba92b742745175417120a2b9b2a9b497a29792b642a6b265216596b4a2b4715470547562b7424051b46076502150)) = box30485_12_gram26_run0 := by decide +kernel

private theorem box30485_12_gram26_run : box30485_12_gram25_left.bind (run row30485Orientation.signs 30 0xb4a9a9b7b4a7ba97b7a4b794b4a2ba92b742745175417120a2b9b2a9b497a29792b642a6b265216596b4a2b4715470547562b7424051b46076502150) = box30485_12_gram26_run0 :=
  box30485_12_gram26_run0_eq

def box30485_12_gram26 : Tree 12 := .close 30 0xb4a9a9b7b4a7ba97b7a4b794b4a2ba92b742745175417120a2b9b2a9b497a29792b642a6b265216596b4a2b4715470547562b7424051b46076502150
private theorem box30485_12_gram26_checked : box30485_12_gram26.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box30485_12_gram26_run (by decide +kernel)

private def box30485_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram25_right.bind (run row30485Orientation.signs 4 0xa2b9a29792b6b265))).map Grid.toRows)
private def box30485_12_gram27_run0 : Option (Grid 12) := box30485_12_gram27_run0Rows.map Grid.ofRows
private theorem box30485_12_gram27_run0_eq : (box30485_12_gram25_right.bind (run row30485Orientation.signs 4 0xa2b9a29792b6b265)) = box30485_12_gram27_run0 := by decide +kernel

private theorem box30485_12_gram27_run : box30485_12_gram25_right.bind (run row30485Orientation.signs 4 0xa2b9a29792b6b265) = box30485_12_gram27_run0 :=
  box30485_12_gram27_run0_eq

def box30485_12_gram27 : Tree 12 := .close 4 0xa2b9a29792b6b265
private theorem box30485_12_gram27_checked : box30485_12_gram27.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box30485_12_gram27_run (by decide +kernel)

def box30485_12_gram25 : Tree 12 := .split 72 0xb2a971a9b497a29792749174b74250425041712092ba705440727562b05276502150b49742a6a2b4b7425041b4974072b742b2a9b49742a6a2b492747054b742b49742a6a2b4b742b497a29792b642a6a2b4b742b2a9b49742a6a2b4b742b2a9b497b742b497a297b742b49792b691a4a154b762b452b2a9a29792b621b6b7a5b26565a49274a5649654925491544051 5 6 (128170570818548) box30485_12_gram26 box30485_12_gram27
private theorem box30485_12_gram25_checked : box30485_12_gram25.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box30485_12_gram25_run box30485_12_gram25_left_eq box30485_12_gram25_right_eq box30485_12_gram26_checked box30485_12_gram27_checked

def box30485_12_gram21 : Tree 12 := .split 0 0x0 4 5 (53596860120673) box30485_12_gram22 box30485_12_gram25
private theorem box30485_12_gram21_checked : box30485_12_gram21.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box30485_12_gram21_run box30485_12_gram21_left_eq box30485_12_gram21_right_eq box30485_12_gram22_checked box30485_12_gram25_checked

private def box30485_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram20_right.bind (run row30485Orientation.signs 9 0x704343824051846550747054506265424051))).map Grid.toRows)
private def box30485_12_gram28_run0 : Option (Grid 12) := box30485_12_gram28_run0Rows.map Grid.ofRows
private theorem box30485_12_gram28_run0_eq : (box30485_12_gram20_right.bind (run row30485Orientation.signs 9 0x704343824051846550747054506265424051)) = box30485_12_gram28_run0 := by decide +kernel

private theorem box30485_12_gram28_run : box30485_12_gram20_right.bind (run row30485Orientation.signs 9 0x704343824051846550747054506265424051) = box30485_12_gram28_run0 :=
  box30485_12_gram28_run0_eq

def box30485_12_gram28 : Tree 12 := .close 9 0x704343824051846550747054506265424051
private theorem box30485_12_gram28_checked : box30485_12_gram28.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box30485_12_gram28_run (by decide +kernel)

def box30485_12_gram20 : Tree 12 := .split 5 0x508676a565a454615061 4 5 (80605558756888) box30485_12_gram21 box30485_12_gram28
theorem box30485_12_gram20_checked : box30485_12_gram20.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_12_gram20_run box30485_12_gram20_left_eq box30485_12_gram20_right_eq box30485_12_gram21_checked box30485_12_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
