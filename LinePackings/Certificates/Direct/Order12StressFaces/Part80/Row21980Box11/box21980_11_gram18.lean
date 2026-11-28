module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box11.Bounds

/-! # Gram checks for row 21980 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21980_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram6_right.bind (run row21980Orientation.signs 1 0x6310))).map Grid.toRows)
private def box21980_11_gram18_run0 : Option (Grid 12) := box21980_11_gram18_run0Rows.map Grid.ofRows
private theorem box21980_11_gram18_run0_eq : (box21980_11_gram6_right.bind (run row21980Orientation.signs 1 0x6310)) = box21980_11_gram18_run0 := by decide +kernel

private theorem box21980_11_gram18_run : box21980_11_gram6_right.bind (run row21980Orientation.signs 1 0x6310) = box21980_11_gram18_run0 :=
  box21980_11_gram18_run0_eq

private def box21980_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram18_run0 0 0 1 2 (72483387264804) false).map Grid.toRows)
private def box21980_11_gram18_left : Option (Grid 12) := box21980_11_gram18_leftRows.map Grid.ofRows
private theorem box21980_11_gram18_left_eq : splitChild? row21980Orientation.signs box21980_11_gram18_run0 0 0 1 2 (72483387264804) false = box21980_11_gram18_left := by decide +kernel

private def box21980_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram18_run0 0 0 1 2 (72483387264804) true).map Grid.toRows)
private def box21980_11_gram18_right : Option (Grid 12) := box21980_11_gram18_rightRows.map Grid.ofRows
private theorem box21980_11_gram18_right_eq : splitChild? row21980Orientation.signs box21980_11_gram18_run0 0 0 1 2 (72483387264804) true = box21980_11_gram18_right := by decide +kernel

private def box21980_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram18_left.bind (run row21980Orientation.signs 4 0x6431632143213210))).map Grid.toRows)
private def box21980_11_gram19_run0 : Option (Grid 12) := box21980_11_gram19_run0Rows.map Grid.ofRows
private theorem box21980_11_gram19_run0_eq : (box21980_11_gram18_left.bind (run row21980Orientation.signs 4 0x6431632143213210)) = box21980_11_gram19_run0 := by decide +kernel

private theorem box21980_11_gram19_run : box21980_11_gram18_left.bind (run row21980Orientation.signs 4 0x6431632143213210) = box21980_11_gram19_run0 :=
  box21980_11_gram19_run0_eq

def box21980_11_gram19 : Tree 12 := .close 4 0x6431632143213210
private theorem box21980_11_gram19_checked : box21980_11_gram19.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box21980_11_gram19_run (by decide +kernel)

private def box21980_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram18_right.bind (run row21980Orientation.signs 7 0xb352b251b1a5a152542143213210))).map Grid.toRows)
private def box21980_11_gram20_run0 : Option (Grid 12) := box21980_11_gram20_run0Rows.map Grid.ofRows
private theorem box21980_11_gram20_run0_eq : (box21980_11_gram18_right.bind (run row21980Orientation.signs 7 0xb352b251b1a5a152542143213210)) = box21980_11_gram20_run0 := by decide +kernel

private theorem box21980_11_gram20_run : box21980_11_gram18_right.bind (run row21980Orientation.signs 7 0xb352b251b1a5a152542143213210) = box21980_11_gram20_run0 :=
  box21980_11_gram20_run0_eq

private def box21980_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram20_run0 0 0 1 6 (-103018954937408) false).map Grid.toRows)
private def box21980_11_gram20_left : Option (Grid 12) := box21980_11_gram20_leftRows.map Grid.ofRows
private theorem box21980_11_gram20_left_eq : splitChild? row21980Orientation.signs box21980_11_gram20_run0 0 0 1 6 (-103018954937408) false = box21980_11_gram20_left := by decide +kernel

private def box21980_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram20_run0 0 0 1 6 (-103018954937408) true).map Grid.toRows)
private def box21980_11_gram20_right : Option (Grid 12) := box21980_11_gram20_rightRows.map Grid.ofRows
private theorem box21980_11_gram20_right_eq : splitChild? row21980Orientation.signs box21980_11_gram20_run0 0 0 1 6 (-103018954937408) true = box21980_11_gram20_right := by decide +kernel

private def box21980_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram20_left.bind (run row21980Orientation.signs 7 0x436163104051603163b95461b641))).map Grid.toRows)
private def box21980_11_gram21_run0 : Option (Grid 12) := box21980_11_gram21_run0Rows.map Grid.ofRows
private theorem box21980_11_gram21_run0_eq : (box21980_11_gram20_left.bind (run row21980Orientation.signs 7 0x436163104051603163b95461b641)) = box21980_11_gram21_run0 := by decide +kernel

private theorem box21980_11_gram21_run : box21980_11_gram20_left.bind (run row21980Orientation.signs 7 0x436163104051603163b95461b641) = box21980_11_gram21_run0 :=
  box21980_11_gram21_run0_eq

private def box21980_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram21_run0 0 0 1 2 (79948610040640) false).map Grid.toRows)
private def box21980_11_gram21_left : Option (Grid 12) := box21980_11_gram21_leftRows.map Grid.ofRows
private theorem box21980_11_gram21_left_eq : splitChild? row21980Orientation.signs box21980_11_gram21_run0 0 0 1 2 (79948610040640) false = box21980_11_gram21_left := by decide +kernel

private def box21980_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_11_gram21_run0 0 0 1 2 (79948610040640) true).map Grid.toRows)
private def box21980_11_gram21_right : Option (Grid 12) := box21980_11_gram21_rightRows.map Grid.ofRows
private theorem box21980_11_gram21_right_eq : splitChild? row21980Orientation.signs box21980_11_gram21_run0 0 0 1 2 (79948610040640) true = box21980_11_gram21_right := by decide +kernel

private def box21980_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram21_left.bind (run row21980Orientation.signs 4 0x2061603163213210))).map Grid.toRows)
private def box21980_11_gram22_run0 : Option (Grid 12) := box21980_11_gram22_run0Rows.map Grid.ofRows
private theorem box21980_11_gram22_run0_eq : (box21980_11_gram21_left.bind (run row21980Orientation.signs 4 0x2061603163213210)) = box21980_11_gram22_run0 := by decide +kernel

private theorem box21980_11_gram22_run : box21980_11_gram21_left.bind (run row21980Orientation.signs 4 0x2061603163213210) = box21980_11_gram22_run0 :=
  box21980_11_gram22_run0_eq

def box21980_11_gram22 : Tree 12 := .close 4 0x2061603163213210
private theorem box21980_11_gram22_checked : box21980_11_gram22.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box21980_11_gram22_run (by decide +kernel)

private def box21980_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram21_right.bind (run row21980Orientation.signs 32 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5b065a253a0439043a382a342a042a132813282714051b6415421b321b6909460a940b2964276a9b5b1a5b065a065a2539043a382a152a342a142a04281328271426174514051b641b690956094609260a640b4a5b1a5a065956392634263a2539043a3827162a1428132827154614361652194604260a6407120631090437062653243614061603163219460631063b992439043b3528132a051b6416031b021946063b9b4a5b1a582539043a152b05240515421b32153214321502194603210))).map Grid.toRows)
private def box21980_11_gram23_run0 : Option (Grid 12) := box21980_11_gram23_run0Rows.map Grid.ofRows
private theorem box21980_11_gram23_run0_eq : (box21980_11_gram21_right.bind (run row21980Orientation.signs 32 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5b065a253a0439043a382a342a042a132813282714051b6415421b321b6909460a940b2964276a9b5b1a5b065a065a2539043a382a152a342a142a04281328271426174514051b641b690956094609260a640b4a5b1a5a065956392634263a2539043a3827162a1428132827154614361652194604260a6407120631090437062653243614061603163219460631063b992439043b3528132a051b6416031b021946063b9b4a5b1a582539043a152b05240515421b32153214321502194603210)) = box21980_11_gram23_run0 := by decide +kernel

private def box21980_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram23_run0.bind (run row21980Orientation.signs 32 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5b065a253a0439043a382a342a042a132813282714051b6415421b321b6909460a940b2964276a9b5b1a5b065a065a2539043a382a152a342a142a04281328271426174514051b641b690956094609260a640b4a5b1a5a065956392634263a2539043a3827162a1428132827154614361652194604260a6407120631090437062))).map Grid.toRows)
private def box21980_11_gram23_run32 : Option (Grid 12) := box21980_11_gram23_run32Rows.map Grid.ofRows
private theorem box21980_11_gram23_run32_eq : (box21980_11_gram23_run0.bind (run row21980Orientation.signs 32 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5b065a253a0439043a382a342a042a132813282714051b6415421b321b6909460a940b2964276a9b5b1a5b065a065a2539043a382a152a342a142a04281328271426174514051b641b690956094609260a640b4a5b1a5a065956392634263a2539043a3827162a1428132827154614361652194604260a6407120631090437062)) = box21980_11_gram23_run32 := by decide +kernel

private def box21980_11_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram23_run32.bind (run row21980Orientation.signs 32 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5b065a253a0439043a382a342a042a132813282714051b6415421b321b6909460a940b2964276a9b5b1a5b065a065a2539043a382a152a342a142a04281328271))).map Grid.toRows)
private def box21980_11_gram23_run64 : Option (Grid 12) := box21980_11_gram23_run64Rows.map Grid.ofRows
private theorem box21980_11_gram23_run64_eq : (box21980_11_gram23_run32.bind (run row21980Orientation.signs 32 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5b065a253a0439043a382a342a042a132813282714051b6415421b321b6909460a940b2964276a9b5b1a5b065a065a2539043a382a152a342a142a04281328271)) = box21980_11_gram23_run64 := by decide +kernel

private def box21980_11_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram23_run64.bind (run row21980Orientation.signs 32 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5))).map Grid.toRows)
private def box21980_11_gram23_run96 : Option (Grid 12) := box21980_11_gram23_run96Rows.map Grid.ofRows
private theorem box21980_11_gram23_run96_eq : (box21980_11_gram23_run64.bind (run row21980Orientation.signs 32 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5)) = box21980_11_gram23_run96 := by decide +kernel

private def box21980_11_gram23_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram23_run96.bind (run row21980Orientation.signs 21 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b490))).map Grid.toRows)
private def box21980_11_gram23_run128 : Option (Grid 12) := box21980_11_gram23_run128Rows.map Grid.ofRows
private theorem box21980_11_gram23_run128_eq : (box21980_11_gram23_run96.bind (run row21980Orientation.signs 21 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b490)) = box21980_11_gram23_run128 := by decide +kernel

private theorem box21980_11_gram23_run : box21980_11_gram21_right.bind (run row21980Orientation.signs 149 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5b065a253a0439043a382a342a042a132813282714051b6415421b321b6909460a940b2964276a9b5b1a5b065a065a2539043a382a152a342a142a04281328271426174514051b641b690956094609260a640b4a5b1a5a065956392634263a2539043a3827162a1428132827154614361652194604260a6407120631090437062653243614061603163219460631063b992439043b3528132a051b6416031b021946063b9b4a5b1a582539043a152b05240515421b32153214321502194603210) = box21980_11_gram23_run128 :=
  run_from_eq row21980Orientation.signs 32 117 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5b065a253a0439043a382a342a042a132813282714051b6415421b321b6909460a940b2964276a9b5b1a5b065a065a2539043a382a152a342a142a04281328271426174514051b641b690956094609260a640b4a5b1a5a065956392634263a2539043a3827162a1428132827154614361652194604260a6407120631090437062653243614061603163219460631063b992439043b3528132a051b6416031b021946063b9b4a5b1a582539043a152b05240515421b32153214321502194603210 box21980_11_gram23_run0_eq (run_from_eq row21980Orientation.signs 32 85 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5b065a253a0439043a382a342a042a132813282714051b6415421b321b6909460a940b2964276a9b5b1a5b065a065a2539043a382a152a342a142a04281328271426174514051b641b690956094609260a640b4a5b1a5a065956392634263a2539043a3827162a1428132827154614361652194604260a6407120631090437062 box21980_11_gram23_run32_eq (run_from_eq row21980Orientation.signs 32 53 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5b065a253a0439043a382a342a042a132813282714051b6415421b321b6909460a940b2964276a9b5b1a5b065a065a2539043a382a152a342a142a04281328271 box21980_11_gram23_run64_eq (run_from_eq row21980Orientation.signs 32 21 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5 box21980_11_gram23_run96_eq (box21980_11_gram23_run128_eq))))

def box21980_11_gram23 : Tree 12 := .close 149 0xb6a5b695659395636532a640631095ba63b9a9b59563a043a38265328271b3614361b6416031b690b4909460a940631095ba63b9a9b5a2b5b1a5b065b0949563a0439043a3826532a132813282714361b6416031b32194b0b6909460a94095ba63b9b296b096b4a5b1a5b065a253a0439043a382a342a042a132813282714051b6415421b321b6909460a940b2964276a9b5b1a5b065a065a2539043a382a152a342a142a04281328271426174514051b641b690956094609260a640b4a5b1a5a065956392634263a2539043a3827162a1428132827154614361652194604260a6407120631090437062653243614061603163219460631063b992439043b3528132a051b6416031b021946063b9b4a5b1a582539043a152b05240515421b32153214321502194603210
private theorem box21980_11_gram23_checked : box21980_11_gram23.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box21980_11_gram23_run (by decide +kernel)

def box21980_11_gram21 : Tree 12 := .split 7 0x436163104051603163b95461b641 1 2 (79948610040640) box21980_11_gram22 box21980_11_gram23
private theorem box21980_11_gram21_checked : box21980_11_gram21.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box21980_11_gram21_run box21980_11_gram21_left_eq box21980_11_gram21_right_eq box21980_11_gram22_checked box21980_11_gram23_checked

private def box21980_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_11_gram20_right.bind (run row21980Orientation.signs 5 0x10323261634163216310))).map Grid.toRows)
private def box21980_11_gram24_run0 : Option (Grid 12) := box21980_11_gram24_run0Rows.map Grid.ofRows
private theorem box21980_11_gram24_run0_eq : (box21980_11_gram20_right.bind (run row21980Orientation.signs 5 0x10323261634163216310)) = box21980_11_gram24_run0 := by decide +kernel

private theorem box21980_11_gram24_run : box21980_11_gram20_right.bind (run row21980Orientation.signs 5 0x10323261634163216310) = box21980_11_gram24_run0 :=
  box21980_11_gram24_run0_eq

def box21980_11_gram24 : Tree 12 := .close 5 0x10323261634163216310
private theorem box21980_11_gram24_checked : box21980_11_gram24.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box21980_11_gram24_run (by decide +kernel)

def box21980_11_gram20 : Tree 12 := .split 7 0xb352b251b1a5a152542143213210 1 6 (-103018954937408) box21980_11_gram21 box21980_11_gram24
private theorem box21980_11_gram20_checked : box21980_11_gram20.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box21980_11_gram20_run box21980_11_gram20_left_eq box21980_11_gram20_right_eq box21980_11_gram21_checked box21980_11_gram24_checked

def box21980_11_gram18 : Tree 12 := .split 1 0x6310 1 2 (72483387264804) box21980_11_gram19 box21980_11_gram20
theorem box21980_11_gram18_checked : box21980_11_gram18.checkToFrom row21980Orientation.signs (fun _ => false) box21980_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box21980_11_gram18_run box21980_11_gram18_left_eq box21980_11_gram18_right_eq box21980_11_gram19_checked box21980_11_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
