module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.Bounds

/-! # Gram checks for row 27689 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram81_left.bind (run row27689Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27689_13_gram82_run0 : Option (Grid 12) := box27689_13_gram82_run0Rows.map Grid.ofRows
private theorem box27689_13_gram82_run0_eq : (box27689_13_gram81_left.bind (run row27689Orientation.signs 1 0xb387)) = box27689_13_gram82_run0 := by decide +kernel

private theorem box27689_13_gram82_run : box27689_13_gram81_left.bind (run row27689Orientation.signs 1 0xb387) = box27689_13_gram82_run0 :=
  box27689_13_gram82_run0_eq

private def box27689_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram82_run0 0 0 1 7 (-49564264991084) false).map Grid.toRows)
private def box27689_13_gram82_left : Option (Grid 12) := box27689_13_gram82_leftRows.map Grid.ofRows
private theorem box27689_13_gram82_left_eq : splitChild? row27689Orientation.signs box27689_13_gram82_run0 0 0 1 7 (-49564264991084) false = box27689_13_gram82_left := by decide +kernel

private def box27689_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram82_run0 0 0 1 7 (-49564264991084) true).map Grid.toRows)
private def box27689_13_gram82_right : Option (Grid 12) := box27689_13_gram82_rightRows.map Grid.ofRows
private theorem box27689_13_gram82_right_eq : splitChild? row27689Orientation.signs box27689_13_gram82_run0 0 0 1 7 (-49564264991084) true = box27689_13_gram82_right := by decide +kernel

private def box27689_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram82_left.bind (run row27689Orientation.signs 5 0x75a1a471a18781738271))).map Grid.toRows)
private def box27689_13_gram83_run0 : Option (Grid 12) := box27689_13_gram83_run0Rows.map Grid.ofRows
private theorem box27689_13_gram83_run0_eq : (box27689_13_gram82_left.bind (run row27689Orientation.signs 5 0x75a1a471a18781738271)) = box27689_13_gram83_run0 := by decide +kernel

private theorem box27689_13_gram83_run : box27689_13_gram82_left.bind (run row27689Orientation.signs 5 0x75a1a471a18781738271) = box27689_13_gram83_run0 :=
  box27689_13_gram83_run0_eq

private def box27689_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram83_run0 0 0 3 7 (87082582046288) false).map Grid.toRows)
private def box27689_13_gram83_left : Option (Grid 12) := box27689_13_gram83_leftRows.map Grid.ofRows
private theorem box27689_13_gram83_left_eq : splitChild? row27689Orientation.signs box27689_13_gram83_run0 0 0 3 7 (87082582046288) false = box27689_13_gram83_left := by decide +kernel

private def box27689_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram83_run0 0 0 3 7 (87082582046288) true).map Grid.toRows)
private def box27689_13_gram83_right : Option (Grid 12) := box27689_13_gram83_rightRows.map Grid.ofRows
private theorem box27689_13_gram83_right_eq : splitChild? row27689Orientation.signs box27689_13_gram83_run0 0 0 3 7 (87082582046288) true = box27689_13_gram83_right := by decide +kernel

private def box27689_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram83_left.bind (run row27689Orientation.signs 9 0x75a3537175a3a05143a7b387a387a1878173))).map Grid.toRows)
private def box27689_13_gram84_run0 : Option (Grid 12) := box27689_13_gram84_run0Rows.map Grid.ofRows
private theorem box27689_13_gram84_run0_eq : (box27689_13_gram83_left.bind (run row27689Orientation.signs 9 0x75a3537175a3a05143a7b387a387a1878173)) = box27689_13_gram84_run0 := by decide +kernel

private theorem box27689_13_gram84_run : box27689_13_gram83_left.bind (run row27689Orientation.signs 9 0x75a3537175a3a05143a7b387a387a1878173) = box27689_13_gram84_run0 :=
  box27689_13_gram84_run0_eq

private def box27689_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram84_run0 0 0 1 7 (-60505251435462) false).map Grid.toRows)
private def box27689_13_gram84_left : Option (Grid 12) := box27689_13_gram84_leftRows.map Grid.ofRows
private theorem box27689_13_gram84_left_eq : splitChild? row27689Orientation.signs box27689_13_gram84_run0 0 0 1 7 (-60505251435462) false = box27689_13_gram84_left := by decide +kernel

private def box27689_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram84_run0 0 0 1 7 (-60505251435462) true).map Grid.toRows)
private def box27689_13_gram84_right : Option (Grid 12) := box27689_13_gram84_rightRows.map Grid.ofRows
private theorem box27689_13_gram84_right_eq : splitChild? row27689Orientation.signs box27689_13_gram84_run0 0 0 1 7 (-60505251435462) true = box27689_13_gram84_right := by decide +kernel

private def box27689_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram84_left.bind (run row27689Orientation.signs 32 0xb193b375b175b576b58686b186217621b176617575a3b193b37576212180b58661758273807386b1857153717051862176213270b176617575a3b5735371705176212180617575a38273807353717621327061757051762132a021806185618475a38273807385715371a05170514031327084a7a187648575a3b19385738173a0735073a453914386718571547153714371827132717031))).map Grid.toRows)
private def box27689_13_gram85_run0 : Option (Grid 12) := box27689_13_gram85_run0Rows.map Grid.ofRows
private theorem box27689_13_gram85_run0_eq : (box27689_13_gram84_left.bind (run row27689Orientation.signs 32 0xb193b375b175b576b58686b186217621b176617575a3b193b37576212180b58661758273807386b1857153717051862176213270b176617575a3b5735371705176212180617575a38273807353717621327061757051762132a021806185618475a38273807385715371a05170514031327084a7a187648575a3b19385738173a0735073a453914386718571547153714371827132717031)) = box27689_13_gram85_run0 := by decide +kernel

private def box27689_13_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram85_run0.bind (run row27689Orientation.signs 32 0xb193b375b175b576b58686b186217621b176617575a3b193b37576212180b58661758273807386b1857153717051862176213270b176617575a3b5735371705176212180617575a382738073537176213270617570517621))).map Grid.toRows)
private def box27689_13_gram85_run32 : Option (Grid 12) := box27689_13_gram85_run32Rows.map Grid.ofRows
private theorem box27689_13_gram85_run32_eq : (box27689_13_gram85_run0.bind (run row27689Orientation.signs 32 0xb193b375b175b576b58686b186217621b176617575a3b193b37576212180b58661758273807386b1857153717051862176213270b176617575a3b5735371705176212180617575a382738073537176213270617570517621)) = box27689_13_gram85_run32 := by decide +kernel

private def box27689_13_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram85_run32.bind (run row27689Orientation.signs 12 0xb193b375b175b576b58686b186217621b176617575a3b193))).map Grid.toRows)
private def box27689_13_gram85_run64 : Option (Grid 12) := box27689_13_gram85_run64Rows.map Grid.ofRows
private theorem box27689_13_gram85_run64_eq : (box27689_13_gram85_run32.bind (run row27689Orientation.signs 12 0xb193b375b175b576b58686b186217621b176617575a3b193)) = box27689_13_gram85_run64 := by decide +kernel

private theorem box27689_13_gram85_run : box27689_13_gram84_left.bind (run row27689Orientation.signs 76 0xb193b375b175b576b58686b186217621b176617575a3b193b37576212180b58661758273807386b1857153717051862176213270b176617575a3b5735371705176212180617575a38273807353717621327061757051762132a021806185618475a38273807385715371a05170514031327084a7a187648575a3b19385738173a0735073a453914386718571547153714371827132717031) = box27689_13_gram85_run64 :=
  run_from_eq row27689Orientation.signs 32 44 0xb193b375b175b576b58686b186217621b176617575a3b193b37576212180b58661758273807386b1857153717051862176213270b176617575a3b5735371705176212180617575a38273807353717621327061757051762132a021806185618475a38273807385715371a05170514031327084a7a187648575a3b19385738173a0735073a453914386718571547153714371827132717031 box27689_13_gram85_run0_eq (run_from_eq row27689Orientation.signs 32 12 0xb193b375b175b576b58686b186217621b176617575a3b193b37576212180b58661758273807386b1857153717051862176213270b176617575a3b5735371705176212180617575a382738073537176213270617570517621 box27689_13_gram85_run32_eq (box27689_13_gram85_run64_eq))

private def box27689_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram85_run64 0 0 3 7 (81542700055866) false).map Grid.toRows)
private def box27689_13_gram85_left : Option (Grid 12) := box27689_13_gram85_leftRows.map Grid.ofRows
private theorem box27689_13_gram85_left_eq : splitChild? row27689Orientation.signs box27689_13_gram85_run64 0 0 3 7 (81542700055866) false = box27689_13_gram85_left := by decide +kernel

private def box27689_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram85_run64 0 0 3 7 (81542700055866) true).map Grid.toRows)
private def box27689_13_gram85_right : Option (Grid 12) := box27689_13_gram85_rightRows.map Grid.ofRows
private theorem box27689_13_gram85_right_eq : splitChild? row27689Orientation.signs box27689_13_gram85_run64 0 0 3 7 (81542700055866) true = box27689_13_gram85_right := by decide +kernel

private def box27689_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram85_left.bind (run row27689Orientation.signs 28 0xb2818271b26121b6b1866175b18475a37681b281847186217621b4902180a387b193b0838273817380739143b07286b14371b26170313270))).map Grid.toRows)
private def box27689_13_gram86_run0 : Option (Grid 12) := box27689_13_gram86_run0Rows.map Grid.ofRows
private theorem box27689_13_gram86_run0_eq : (box27689_13_gram85_left.bind (run row27689Orientation.signs 28 0xb2818271b26121b6b1866175b18475a37681b281847186217621b4902180a387b193b0838273817380739143b07286b14371b26170313270)) = box27689_13_gram86_run0 := by decide +kernel

private theorem box27689_13_gram86_run : box27689_13_gram85_left.bind (run row27689Orientation.signs 28 0xb2818271b26121b6b1866175b18475a37681b281847186217621b4902180a387b193b0838273817380739143b07286b14371b26170313270) = box27689_13_gram86_run0 :=
  box27689_13_gram86_run0_eq

def box27689_13_gram86 : Tree 12 := .close 28 0xb2818271b26121b6b1866175b18475a37681b281847186217621b4902180a387b193b0838273817380739143b07286b14371b26170313270
private theorem box27689_13_gram86_checked : box27689_13_gram86.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram85_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram86_run (by decide +kernel)

private def box27689_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram85_right.bind (run row27689Orientation.signs 18 0x81b66175b18475a38471537186217621b4902180b083827381738073b072b26170313270))).map Grid.toRows)
private def box27689_13_gram87_run0 : Option (Grid 12) := box27689_13_gram87_run0Rows.map Grid.ofRows
private theorem box27689_13_gram87_run0_eq : (box27689_13_gram85_right.bind (run row27689Orientation.signs 18 0x81b66175b18475a38471537186217621b4902180b083827381738073b072b26170313270)) = box27689_13_gram87_run0 := by decide +kernel

private theorem box27689_13_gram87_run : box27689_13_gram85_right.bind (run row27689Orientation.signs 18 0x81b66175b18475a38471537186217621b4902180b083827381738073b072b26170313270) = box27689_13_gram87_run0 :=
  box27689_13_gram87_run0_eq

def box27689_13_gram87 : Tree 12 := .close 18 0x81b66175b18475a38471537186217621b4902180b083827381738073b072b26170313270
private theorem box27689_13_gram87_checked : box27689_13_gram87.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram87_run (by decide +kernel)

def box27689_13_gram85 : Tree 12 := .split 76 0xb193b375b175b576b58686b186217621b176617575a3b193b37576212180b58661758273807386b1857153717051862176213270b176617575a3b5735371705176212180617575a38273807353717621327061757051762132a021806185618475a38273807385715371a05170514031327084a7a187648575a3b19385738173a0735073a453914386718571547153714371827132717031 3 7 (81542700055866) box27689_13_gram86 box27689_13_gram87
private theorem box27689_13_gram85_checked : box27689_13_gram85.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram85_run box27689_13_gram85_left_eq box27689_13_gram85_right_eq box27689_13_gram86_checked box27689_13_gram87_checked

private def box27689_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram84_right.bind (run row27689Orientation.signs 6 0x61a575a3a187817353717031))).map Grid.toRows)
private def box27689_13_gram88_run0 : Option (Grid 12) := box27689_13_gram88_run0Rows.map Grid.ofRows
private theorem box27689_13_gram88_run0_eq : (box27689_13_gram84_right.bind (run row27689Orientation.signs 6 0x61a575a3a187817353717031)) = box27689_13_gram88_run0 := by decide +kernel

private theorem box27689_13_gram88_run : box27689_13_gram84_right.bind (run row27689Orientation.signs 6 0x61a575a3a187817353717031) = box27689_13_gram88_run0 :=
  box27689_13_gram88_run0_eq

private def box27689_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram88_run0 0 0 3 7 (81542700055866) false).map Grid.toRows)
private def box27689_13_gram88_left : Option (Grid 12) := box27689_13_gram88_leftRows.map Grid.ofRows
private theorem box27689_13_gram88_left_eq : splitChild? row27689Orientation.signs box27689_13_gram88_run0 0 0 3 7 (81542700055866) false = box27689_13_gram88_left := by decide +kernel

private def box27689_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram88_run0 0 0 3 7 (81542700055866) true).map Grid.toRows)
private def box27689_13_gram88_right : Option (Grid 12) := box27689_13_gram88_rightRows.map Grid.ofRows
private theorem box27689_13_gram88_right_eq : splitChild? row27689Orientation.signs box27689_13_gram88_run0 0 0 3 7 (81542700055866) true = box27689_13_gram88_right := by decide +kernel

private def box27689_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram88_left.bind (run row27689Orientation.signs 32 0x70b6b0836083807370b26372b072607286b176b1b781b2618621762163b8b186b176617586b186217621b176617575a3b193b08382732173762132a03270b387a387617575a381732173a073807391435371437170313270))).map Grid.toRows)
private def box27689_13_gram89_run0 : Option (Grid 12) := box27689_13_gram89_run0Rows.map Grid.ofRows
private theorem box27689_13_gram89_run0_eq : (box27689_13_gram88_left.bind (run row27689Orientation.signs 32 0x70b6b0836083807370b26372b072607286b176b1b781b2618621762163b8b186b176617586b186217621b176617575a3b193b08382732173762132a03270b387a387617575a381732173a073807391435371437170313270)) = box27689_13_gram89_run0 := by decide +kernel

private def box27689_13_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram89_run0.bind (run row27689Orientation.signs 12 0x70b6b0836083807370b26372b072607286b176b1b781b261))).map Grid.toRows)
private def box27689_13_gram89_run32 : Option (Grid 12) := box27689_13_gram89_run32Rows.map Grid.ofRows
private theorem box27689_13_gram89_run32_eq : (box27689_13_gram89_run0.bind (run row27689Orientation.signs 12 0x70b6b0836083807370b26372b072607286b176b1b781b261)) = box27689_13_gram89_run32 := by decide +kernel

private theorem box27689_13_gram89_run : box27689_13_gram88_left.bind (run row27689Orientation.signs 44 0x70b6b0836083807370b26372b072607286b176b1b781b2618621762163b8b186b176617586b186217621b176617575a3b193b08382732173762132a03270b387a387617575a381732173a073807391435371437170313270) = box27689_13_gram89_run32 :=
  run_from_eq row27689Orientation.signs 32 12 0x70b6b0836083807370b26372b072607286b176b1b781b2618621762163b8b186b176617586b186217621b176617575a3b193b08382732173762132a03270b387a387617575a381732173a073807391435371437170313270 box27689_13_gram89_run0_eq (box27689_13_gram89_run32_eq)

def box27689_13_gram89 : Tree 12 := .close 44 0x70b6b0836083807370b26372b072607286b176b1b781b2618621762163b8b186b176617586b186217621b176617575a3b193b08382732173762132a03270b387a387617575a381732173a073807391435371437170313270
private theorem box27689_13_gram89_checked : box27689_13_gram89.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram88_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram89_run (by decide +kernel)

private def box27689_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram88_right.bind (run row27689Orientation.signs 32 0x706276b1b781603163b861b8b186617575a3b193b37286b1b7815371b2618621762132a0b176617575a38273b173a073762132a021803270a387b175617575a3b57382738173a0738073914360725371437170313270))).map Grid.toRows)
private def box27689_13_gram90_run0 : Option (Grid 12) := box27689_13_gram90_run0Rows.map Grid.ofRows
private theorem box27689_13_gram90_run0_eq : (box27689_13_gram88_right.bind (run row27689Orientation.signs 32 0x706276b1b781603163b861b8b186617575a3b193b37286b1b7815371b2618621762132a0b176617575a38273b173a073762132a021803270a387b175617575a3b57382738173a0738073914360725371437170313270)) = box27689_13_gram90_run0 := by decide +kernel

private def box27689_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram90_run0.bind (run row27689Orientation.signs 11 0x706276b1b781603163b861b8b186617575a3b193b372))).map Grid.toRows)
private def box27689_13_gram90_run32 : Option (Grid 12) := box27689_13_gram90_run32Rows.map Grid.ofRows
private theorem box27689_13_gram90_run32_eq : (box27689_13_gram90_run0.bind (run row27689Orientation.signs 11 0x706276b1b781603163b861b8b186617575a3b193b372)) = box27689_13_gram90_run32 := by decide +kernel

private theorem box27689_13_gram90_run : box27689_13_gram88_right.bind (run row27689Orientation.signs 43 0x706276b1b781603163b861b8b186617575a3b193b37286b1b7815371b2618621762132a0b176617575a38273b173a073762132a021803270a387b175617575a3b57382738173a0738073914360725371437170313270) = box27689_13_gram90_run32 :=
  run_from_eq row27689Orientation.signs 32 11 0x706276b1b781603163b861b8b186617575a3b193b37286b1b7815371b2618621762132a0b176617575a38273b173a073762132a021803270a387b175617575a3b57382738173a0738073914360725371437170313270 box27689_13_gram90_run0_eq (box27689_13_gram90_run32_eq)

def box27689_13_gram90 : Tree 12 := .close 43 0x706276b1b781603163b861b8b186617575a3b193b37286b1b7815371b2618621762132a0b176617575a38273b173a073762132a021803270a387b175617575a3b57382738173a0738073914360725371437170313270
private theorem box27689_13_gram90_checked : box27689_13_gram90.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram88_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram90_run (by decide +kernel)

def box27689_13_gram88 : Tree 12 := .split 6 0x61a575a3a187817353717031 3 7 (81542700055866) box27689_13_gram89 box27689_13_gram90
private theorem box27689_13_gram88_checked : box27689_13_gram88.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram84_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram88_run box27689_13_gram88_left_eq box27689_13_gram88_right_eq box27689_13_gram89_checked box27689_13_gram90_checked

def box27689_13_gram84 : Tree 12 := .split 9 0x75a3537175a3a05143a7b387a387a1878173 1 7 (-60505251435462) box27689_13_gram85 box27689_13_gram88
private theorem box27689_13_gram84_checked : box27689_13_gram84.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram84_run box27689_13_gram84_left_eq box27689_13_gram84_right_eq box27689_13_gram85_checked box27689_13_gram88_checked

private def box27689_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram83_right.bind (run row27689Orientation.signs 16 0x327075a353717051503175a3537175a3537175a343a7a3879873817350737031))).map Grid.toRows)
private def box27689_13_gram91_run0 : Option (Grid 12) := box27689_13_gram91_run0Rows.map Grid.ofRows
private theorem box27689_13_gram91_run0_eq : (box27689_13_gram83_right.bind (run row27689Orientation.signs 16 0x327075a353717051503175a3537175a3537175a343a7a3879873817350737031)) = box27689_13_gram91_run0 := by decide +kernel

private theorem box27689_13_gram91_run : box27689_13_gram83_right.bind (run row27689Orientation.signs 16 0x327075a353717051503175a3537175a3537175a343a7a3879873817350737031) = box27689_13_gram91_run0 :=
  box27689_13_gram91_run0_eq

private def box27689_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram91_run0 0 0 1 7 (-60505251435462) false).map Grid.toRows)
private def box27689_13_gram91_left : Option (Grid 12) := box27689_13_gram91_leftRows.map Grid.ofRows
private theorem box27689_13_gram91_left_eq : splitChild? row27689Orientation.signs box27689_13_gram91_run0 0 0 1 7 (-60505251435462) false = box27689_13_gram91_left := by decide +kernel

private def box27689_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram91_run0 0 0 1 7 (-60505251435462) true).map Grid.toRows)
private def box27689_13_gram91_right : Option (Grid 12) := box27689_13_gram91_rightRows.map Grid.ofRows
private theorem box27689_13_gram91_right_eq : splitChild? row27689Orientation.signs box27689_13_gram91_run0 0 0 1 7 (-60505251435462) true = box27689_13_gram91_right := by decide +kernel

private def box27689_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram91_left.bind (run row27689Orientation.signs 32 0xb087b7959754b5939543b372b072b7815471b261435195b8b576b176617575a3b193b0838573914385715471537143517051762121809840b375617575a3b57382738053857184715471537154315031403176212180327061a5a68575a38573827381738073a1538571537143718271327170517031))).map Grid.toRows)
private def box27689_13_gram92_run0 : Option (Grid 12) := box27689_13_gram92_run0Rows.map Grid.ofRows
private theorem box27689_13_gram92_run0_eq : (box27689_13_gram91_left.bind (run row27689Orientation.signs 32 0xb087b7959754b5939543b372b072b7815471b261435195b8b576b176617575a3b193b0838573914385715471537143517051762121809840b375617575a3b57382738053857184715471537154315031403176212180327061a5a68575a38573827381738073a1538571537143718271327170517031)) = box27689_13_gram92_run0 := by decide +kernel

private def box27689_13_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram92_run0.bind (run row27689Orientation.signs 27 0xb087b7959754b5939543b372b072b7815471b261435195b8b576b176617575a3b193b083857391438571547153714351705176212180))).map Grid.toRows)
private def box27689_13_gram92_run32 : Option (Grid 12) := box27689_13_gram92_run32Rows.map Grid.ofRows
private theorem box27689_13_gram92_run32_eq : (box27689_13_gram92_run0.bind (run row27689Orientation.signs 27 0xb087b7959754b5939543b372b072b7815471b261435195b8b576b176617575a3b193b083857391438571547153714351705176212180)) = box27689_13_gram92_run32 := by decide +kernel

private theorem box27689_13_gram92_run : box27689_13_gram91_left.bind (run row27689Orientation.signs 59 0xb087b7959754b5939543b372b072b7815471b261435195b8b576b176617575a3b193b0838573914385715471537143517051762121809840b375617575a3b57382738053857184715471537154315031403176212180327061a5a68575a38573827381738073a1538571537143718271327170517031) = box27689_13_gram92_run32 :=
  run_from_eq row27689Orientation.signs 32 27 0xb087b7959754b5939543b372b072b7815471b261435195b8b576b176617575a3b193b0838573914385715471537143517051762121809840b375617575a3b57382738053857184715471537154315031403176212180327061a5a68575a38573827381738073a1538571537143718271327170517031 box27689_13_gram92_run0_eq (box27689_13_gram92_run32_eq)

def box27689_13_gram92 : Tree 12 := .close 59 0xb087b7959754b5939543b372b072b7815471b261435195b8b576b176617575a3b193b0838573914385715471537143517051762121809840b375617575a3b57382738053857184715471537154315031403176212180327061a5a68575a38573827381738073a1538571537143718271327170517031
private theorem box27689_13_gram92_checked : box27689_13_gram92.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram91_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram92_run (by decide +kernel)

private def box27689_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram91_right.bind (run row27689Orientation.signs 32 0xb084807370b2b072b781b261b490b1766175b184b072b781b2617621b4902180b176617575a3b0838073b072b781b3715371b26170517621b176617575a3b173537176212180b375b175617575a3b573827380734031327061a5a17381735371437170517031))).map Grid.toRows)
private def box27689_13_gram93_run0 : Option (Grid 12) := box27689_13_gram93_run0Rows.map Grid.ofRows
private theorem box27689_13_gram93_run0_eq : (box27689_13_gram91_right.bind (run row27689Orientation.signs 32 0xb084807370b2b072b781b261b490b1766175b184b072b781b2617621b4902180b176617575a3b0838073b072b781b3715371b26170517621b176617575a3b173537176212180b375b175617575a3b573827380734031327061a5a17381735371437170517031)) = box27689_13_gram93_run0 := by decide +kernel

private def box27689_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram93_run0.bind (run row27689Orientation.signs 19 0xb084807370b2b072b781b261b490b1766175b184b072b781b2617621b4902180b176617575a3))).map Grid.toRows)
private def box27689_13_gram93_run32 : Option (Grid 12) := box27689_13_gram93_run32Rows.map Grid.ofRows
private theorem box27689_13_gram93_run32_eq : (box27689_13_gram93_run0.bind (run row27689Orientation.signs 19 0xb084807370b2b072b781b261b490b1766175b184b072b781b2617621b4902180b176617575a3)) = box27689_13_gram93_run32 := by decide +kernel

private theorem box27689_13_gram93_run : box27689_13_gram91_right.bind (run row27689Orientation.signs 51 0xb084807370b2b072b781b261b490b1766175b184b072b781b2617621b4902180b176617575a3b0838073b072b781b3715371b26170517621b176617575a3b173537176212180b375b175617575a3b573827380734031327061a5a17381735371437170517031) = box27689_13_gram93_run32 :=
  run_from_eq row27689Orientation.signs 32 19 0xb084807370b2b072b781b261b490b1766175b184b072b781b2617621b4902180b176617575a3b0838073b072b781b3715371b26170517621b176617575a3b173537176212180b375b175617575a3b573827380734031327061a5a17381735371437170517031 box27689_13_gram93_run0_eq (box27689_13_gram93_run32_eq)

def box27689_13_gram93 : Tree 12 := .close 51 0xb084807370b2b072b781b261b490b1766175b184b072b781b2617621b4902180b176617575a3b0838073b072b781b3715371b26170517621b176617575a3b173537176212180b375b175617575a3b573827380734031327061a5a17381735371437170517031
private theorem box27689_13_gram93_checked : box27689_13_gram93.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram93_run (by decide +kernel)

def box27689_13_gram91 : Tree 12 := .split 16 0x327075a353717051503175a3537175a3537175a343a7a3879873817350737031 1 7 (-60505251435462) box27689_13_gram92 box27689_13_gram93
private theorem box27689_13_gram91_checked : box27689_13_gram91.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram83_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram91_run box27689_13_gram91_left_eq box27689_13_gram91_right_eq box27689_13_gram92_checked box27689_13_gram93_checked

def box27689_13_gram83 : Tree 12 := .split 5 0x75a1a471a18781738271 3 7 (87082582046288) box27689_13_gram84 box27689_13_gram91
private theorem box27689_13_gram83_checked : box27689_13_gram83.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram83_run box27689_13_gram83_left_eq box27689_13_gram83_right_eq box27689_13_gram84_checked box27689_13_gram91_checked

private def box27689_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram82_right.bind (run row27689Orientation.signs 5 0xa087b193914343717031))).map Grid.toRows)
private def box27689_13_gram94_run0 : Option (Grid 12) := box27689_13_gram94_run0Rows.map Grid.ofRows
private theorem box27689_13_gram94_run0_eq : (box27689_13_gram82_right.bind (run row27689Orientation.signs 5 0xa087b193914343717031)) = box27689_13_gram94_run0 := by decide +kernel

private theorem box27689_13_gram94_run : box27689_13_gram82_right.bind (run row27689Orientation.signs 5 0xa087b193914343717031) = box27689_13_gram94_run0 :=
  box27689_13_gram94_run0_eq

private def box27689_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram94_run0 0 0 3 7 (87082582046288) false).map Grid.toRows)
private def box27689_13_gram94_left : Option (Grid 12) := box27689_13_gram94_leftRows.map Grid.ofRows
private theorem box27689_13_gram94_left_eq : splitChild? row27689Orientation.signs box27689_13_gram94_run0 0 0 3 7 (87082582046288) false = box27689_13_gram94_left := by decide +kernel

private def box27689_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram94_run0 0 0 3 7 (87082582046288) true).map Grid.toRows)
private def box27689_13_gram94_right : Option (Grid 12) := box27689_13_gram94_rightRows.map Grid.ofRows
private theorem box27689_13_gram94_right_eq : splitChild? row27689Orientation.signs box27689_13_gram94_run0 0 0 3 7 (87082582046288) true = box27689_13_gram94_right := by decide +kernel

private def box27689_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram94_left.bind (run row27689Orientation.signs 13 0x75a3a273537132a043a775a3a273a47132a0a387a187a0737031))).map Grid.toRows)
private def box27689_13_gram95_run0 : Option (Grid 12) := box27689_13_gram95_run0Rows.map Grid.ofRows
private theorem box27689_13_gram95_run0_eq : (box27689_13_gram94_left.bind (run row27689Orientation.signs 13 0x75a3a273537132a043a775a3a273a47132a0a387a187a0737031)) = box27689_13_gram95_run0 := by decide +kernel

private theorem box27689_13_gram95_run : box27689_13_gram94_left.bind (run row27689Orientation.signs 13 0x75a3a273537132a043a775a3a273a47132a0a387a187a0737031) = box27689_13_gram95_run0 :=
  box27689_13_gram95_run0_eq

private def box27689_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram95_run0 0 0 1 7 (-38623278546706) false).map Grid.toRows)
private def box27689_13_gram95_left : Option (Grid 12) := box27689_13_gram95_leftRows.map Grid.ofRows
private theorem box27689_13_gram95_left_eq : splitChild? row27689Orientation.signs box27689_13_gram95_run0 0 0 1 7 (-38623278546706) false = box27689_13_gram95_left := by decide +kernel

private def box27689_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram95_run0 0 0 1 7 (-38623278546706) true).map Grid.toRows)
private def box27689_13_gram95_right : Option (Grid 12) := box27689_13_gram95_rightRows.map Grid.ofRows
private theorem box27689_13_gram95_right_eq : splitChild? row27689Orientation.signs box27689_13_gram95_run0 0 0 1 7 (-38623278546706) true = box27689_13_gram95_right := by decide +kernel

private def box27689_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram95_left.bind (run row27689Orientation.signs 32 0xb064b083806363726072763286b176b1b7813270631063b864b7b176617586b460b4b1846072763276b1b78164816471637186217621b49063b884a7b176617575a3b083b173b07286b176b1b781a471b3715371b2617051503186217621b176617575a38273b17321738073b781b371537176213270b176a175617521737051503176213270617575a3b173217353717051503176213270b375617575a32173537170515031403132a0a18761a575a3b573a1738173a07350735371437182717031))).map Grid.toRows)
private def box27689_13_gram96_run0 : Option (Grid 12) := box27689_13_gram96_run0Rows.map Grid.ofRows
private theorem box27689_13_gram96_run0_eq : (box27689_13_gram95_left.bind (run row27689Orientation.signs 32 0xb064b083806363726072763286b176b1b7813270631063b864b7b176617586b460b4b1846072763276b1b78164816471637186217621b49063b884a7b176617575a3b083b173b07286b176b1b781a471b3715371b2617051503186217621b176617575a38273b17321738073b781b371537176213270b176a175617521737051503176213270617575a3b173217353717051503176213270b375617575a32173537170515031403132a0a18761a575a3b573a1738173a07350735371437182717031)) = box27689_13_gram96_run0 := by decide +kernel

private def box27689_13_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram96_run0.bind (run row27689Orientation.signs 32 0xb064b083806363726072763286b176b1b7813270631063b864b7b176617586b460b4b1846072763276b1b78164816471637186217621b49063b884a7b176617575a3b083b173b07286b176b1b781a471b3715371b2617051503186217621b176617575a38273b17321738073b781b371537176213270b176a1756175217370515031))).map Grid.toRows)
private def box27689_13_gram96_run32 : Option (Grid 12) := box27689_13_gram96_run32Rows.map Grid.ofRows
private theorem box27689_13_gram96_run32_eq : (box27689_13_gram96_run0.bind (run row27689Orientation.signs 32 0xb064b083806363726072763286b176b1b7813270631063b864b7b176617586b460b4b1846072763276b1b78164816471637186217621b49063b884a7b176617575a3b083b173b07286b176b1b781a471b3715371b2617051503186217621b176617575a38273b17321738073b781b371537176213270b176a1756175217370515031)) = box27689_13_gram96_run32 := by decide +kernel

private def box27689_13_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram96_run32.bind (run row27689Orientation.signs 32 0xb064b083806363726072763286b176b1b7813270631063b864b7b176617586b460b4b1846072763276b1b78164816471637186217621b49063b884a7b176617575a3))).map Grid.toRows)
private def box27689_13_gram96_run64 : Option (Grid 12) := box27689_13_gram96_run64Rows.map Grid.ofRows
private theorem box27689_13_gram96_run64_eq : (box27689_13_gram96_run32.bind (run row27689Orientation.signs 32 0xb064b083806363726072763286b176b1b7813270631063b864b7b176617586b460b4b1846072763276b1b78164816471637186217621b49063b884a7b176617575a3)) = box27689_13_gram96_run64 := by decide +kernel

private def box27689_13_gram96_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram96_run64.bind (run row27689Orientation.signs 1 0xb064))).map Grid.toRows)
private def box27689_13_gram96_run96 : Option (Grid 12) := box27689_13_gram96_run96Rows.map Grid.ofRows
private theorem box27689_13_gram96_run96_eq : (box27689_13_gram96_run64.bind (run row27689Orientation.signs 1 0xb064)) = box27689_13_gram96_run96 := by decide +kernel

private theorem box27689_13_gram96_run : box27689_13_gram95_left.bind (run row27689Orientation.signs 97 0xb064b083806363726072763286b176b1b7813270631063b864b7b176617586b460b4b1846072763276b1b78164816471637186217621b49063b884a7b176617575a3b083b173b07286b176b1b781a471b3715371b2617051503186217621b176617575a38273b17321738073b781b371537176213270b176a175617521737051503176213270617575a3b173217353717051503176213270b375617575a32173537170515031403132a0a18761a575a3b573a1738173a07350735371437182717031) = box27689_13_gram96_run96 :=
  run_from_eq row27689Orientation.signs 32 65 0xb064b083806363726072763286b176b1b7813270631063b864b7b176617586b460b4b1846072763276b1b78164816471637186217621b49063b884a7b176617575a3b083b173b07286b176b1b781a471b3715371b2617051503186217621b176617575a38273b17321738073b781b371537176213270b176a175617521737051503176213270617575a3b173217353717051503176213270b375617575a32173537170515031403132a0a18761a575a3b573a1738173a07350735371437182717031 box27689_13_gram96_run0_eq (run_from_eq row27689Orientation.signs 32 33 0xb064b083806363726072763286b176b1b7813270631063b864b7b176617586b460b4b1846072763276b1b78164816471637186217621b49063b884a7b176617575a3b083b173b07286b176b1b781a471b3715371b2617051503186217621b176617575a38273b17321738073b781b371537176213270b176a1756175217370515031 box27689_13_gram96_run32_eq (run_from_eq row27689Orientation.signs 32 1 0xb064b083806363726072763286b176b1b7813270631063b864b7b176617586b460b4b1846072763276b1b78164816471637186217621b49063b884a7b176617575a3 box27689_13_gram96_run64_eq (box27689_13_gram96_run96_eq)))

def box27689_13_gram96 : Tree 12 := .close 97 0xb064b083806363726072763286b176b1b7813270631063b864b7b176617586b460b4b1846072763276b1b78164816471637186217621b49063b884a7b176617575a3b083b173b07286b176b1b781a471b3715371b2617051503186217621b176617575a38273b17321738073b781b371537176213270b176a175617521737051503176213270617575a3b173217353717051503176213270b375617575a32173537170515031403132a0a18761a575a3b573a1738173a07350735371437182717031
private theorem box27689_13_gram96_checked : box27689_13_gram96.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram95_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram96_run (by decide +kernel)

private def box27689_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram95_right.bind (run row27689Orientation.signs 6 0x317471834381847181748173))).map Grid.toRows)
private def box27689_13_gram97_run0 : Option (Grid 12) := box27689_13_gram97_run0Rows.map Grid.ofRows
private theorem box27689_13_gram97_run0_eq : (box27689_13_gram95_right.bind (run row27689Orientation.signs 6 0x317471834381847181748173)) = box27689_13_gram97_run0 := by decide +kernel

private theorem box27689_13_gram97_run : box27689_13_gram95_right.bind (run row27689Orientation.signs 6 0x317471834381847181748173) = box27689_13_gram97_run0 :=
  box27689_13_gram97_run0_eq

def box27689_13_gram97 : Tree 12 := .close 6 0x317471834381847181748173
private theorem box27689_13_gram97_checked : box27689_13_gram97.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram97_run (by decide +kernel)

def box27689_13_gram95 : Tree 12 := .split 13 0x75a3a273537132a043a775a3a273a47132a0a387a187a0737031 1 7 (-38623278546706) box27689_13_gram96 box27689_13_gram97
private theorem box27689_13_gram95_checked : box27689_13_gram95.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram94_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram95_run box27689_13_gram95_left_eq box27689_13_gram95_right_eq box27689_13_gram96_checked box27689_13_gram97_checked

private def box27689_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram94_right.bind (run row27689Orientation.signs 14 0x43a775a3a471537175a35371b17575a3b193a387a187807391434371))).map Grid.toRows)
private def box27689_13_gram98_run0 : Option (Grid 12) := box27689_13_gram98_run0Rows.map Grid.ofRows
private theorem box27689_13_gram98_run0_eq : (box27689_13_gram94_right.bind (run row27689Orientation.signs 14 0x43a775a3a471537175a35371b17575a3b193a387a187807391434371)) = box27689_13_gram98_run0 := by decide +kernel

private theorem box27689_13_gram98_run : box27689_13_gram94_right.bind (run row27689Orientation.signs 14 0x43a775a3a471537175a35371b17575a3b193a387a187807391434371) = box27689_13_gram98_run0 :=
  box27689_13_gram98_run0_eq

private def box27689_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram98_run0 0 0 1 7 (-38623278546706) false).map Grid.toRows)
private def box27689_13_gram98_left : Option (Grid 12) := box27689_13_gram98_leftRows.map Grid.ofRows
private theorem box27689_13_gram98_left_eq : splitChild? row27689Orientation.signs box27689_13_gram98_run0 0 0 1 7 (-38623278546706) false = box27689_13_gram98_left := by decide +kernel

private def box27689_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram98_run0 0 0 1 7 (-38623278546706) true).map Grid.toRows)
private def box27689_13_gram98_right : Option (Grid 12) := box27689_13_gram98_rightRows.map Grid.ofRows
private theorem box27689_13_gram98_right_eq : splitChild? row27689Orientation.signs box27689_13_gram98_run0 0 0 1 7 (-38623278546706) true = box27689_13_gram98_right := by decide +kernel

private def box27689_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram98_left.bind (run row27689Orientation.signs 32 0xb072b76276b1b781b281b261826121b061b7b175617586b4b184b084b072b7816481b5716471b2617621b4902180b576b176617575a3b08382738073b07286b1b781b3715371b261705150318621762121803270b176617575a3b1738073b78153717051503176212180b176617575a3b173807353717051503176212180b375617575a3b573827380735371827170514031327061a575a3a17381735073537143717031))).map Grid.toRows)
private def box27689_13_gram99_run0 : Option (Grid 12) := box27689_13_gram99_run0Rows.map Grid.ofRows
private theorem box27689_13_gram99_run0_eq : (box27689_13_gram98_left.bind (run row27689Orientation.signs 32 0xb072b76276b1b781b281b261826121b061b7b175617586b4b184b084b072b7816481b5716471b2617621b4902180b576b176617575a3b08382738073b07286b1b781b3715371b261705150318621762121803270b176617575a3b1738073b78153717051503176212180b176617575a3b173807353717051503176212180b375617575a3b573827380735371827170514031327061a575a3a17381735073537143717031)) = box27689_13_gram99_run0 := by decide +kernel

private def box27689_13_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram99_run0.bind (run row27689Orientation.signs 32 0xb072b76276b1b781b281b261826121b061b7b175617586b4b184b084b072b7816481b5716471b2617621b4902180b576b176617575a3b08382738073b07286b1b781b3715371b261705150318621762121803270b176617575a3b1738073b78153717051))).map Grid.toRows)
private def box27689_13_gram99_run32 : Option (Grid 12) := box27689_13_gram99_run32Rows.map Grid.ofRows
private theorem box27689_13_gram99_run32_eq : (box27689_13_gram99_run0.bind (run row27689Orientation.signs 32 0xb072b76276b1b781b281b261826121b061b7b175617586b4b184b084b072b7816481b5716471b2617621b4902180b576b176617575a3b08382738073b07286b1b781b3715371b261705150318621762121803270b176617575a3b1738073b78153717051)) = box27689_13_gram99_run32 := by decide +kernel

private def box27689_13_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram99_run32.bind (run row27689Orientation.signs 18 0xb072b76276b1b781b281b261826121b061b7b175617586b4b184b084b072b7816481b571))).map Grid.toRows)
private def box27689_13_gram99_run64 : Option (Grid 12) := box27689_13_gram99_run64Rows.map Grid.ofRows
private theorem box27689_13_gram99_run64_eq : (box27689_13_gram99_run32.bind (run row27689Orientation.signs 18 0xb072b76276b1b781b281b261826121b061b7b175617586b4b184b084b072b7816481b571)) = box27689_13_gram99_run64 := by decide +kernel

private theorem box27689_13_gram99_run : box27689_13_gram98_left.bind (run row27689Orientation.signs 82 0xb072b76276b1b781b281b261826121b061b7b175617586b4b184b084b072b7816481b5716471b2617621b4902180b576b176617575a3b08382738073b07286b1b781b3715371b261705150318621762121803270b176617575a3b1738073b78153717051503176212180b176617575a3b173807353717051503176212180b375617575a3b573827380735371827170514031327061a575a3a17381735073537143717031) = box27689_13_gram99_run64 :=
  run_from_eq row27689Orientation.signs 32 50 0xb072b76276b1b781b281b261826121b061b7b175617586b4b184b084b072b7816481b5716471b2617621b4902180b576b176617575a3b08382738073b07286b1b781b3715371b261705150318621762121803270b176617575a3b1738073b78153717051503176212180b176617575a3b173807353717051503176212180b375617575a3b573827380735371827170514031327061a575a3a17381735073537143717031 box27689_13_gram99_run0_eq (run_from_eq row27689Orientation.signs 32 18 0xb072b76276b1b781b281b261826121b061b7b175617586b4b184b084b072b7816481b5716471b2617621b4902180b576b176617575a3b08382738073b07286b1b781b3715371b261705150318621762121803270b176617575a3b1738073b78153717051 box27689_13_gram99_run32_eq (box27689_13_gram99_run64_eq))

def box27689_13_gram99 : Tree 12 := .close 82 0xb072b76276b1b781b281b261826121b061b7b175617586b4b184b084b072b7816481b5716471b2617621b4902180b576b176617575a3b08382738073b07286b1b781b3715371b261705150318621762121803270b176617575a3b1738073b78153717051503176212180b176617575a3b173807353717051503176212180b375617575a3b573827380735371827170514031327061a575a3a17381735073537143717031
private theorem box27689_13_gram99_checked : box27689_13_gram99.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram98_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram99_run (by decide +kernel)

private def box27689_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram98_right.bind (run row27689Orientation.signs 5 0x80318174817380434371))).map Grid.toRows)
private def box27689_13_gram100_run0 : Option (Grid 12) := box27689_13_gram100_run0Rows.map Grid.ofRows
private theorem box27689_13_gram100_run0_eq : (box27689_13_gram98_right.bind (run row27689Orientation.signs 5 0x80318174817380434371)) = box27689_13_gram100_run0 := by decide +kernel

private theorem box27689_13_gram100_run : box27689_13_gram98_right.bind (run row27689Orientation.signs 5 0x80318174817380434371) = box27689_13_gram100_run0 :=
  box27689_13_gram100_run0_eq

def box27689_13_gram100 : Tree 12 := .close 5 0x80318174817380434371
private theorem box27689_13_gram100_checked : box27689_13_gram100.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram98_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram100_run (by decide +kernel)

def box27689_13_gram98 : Tree 12 := .split 14 0x43a775a3a471537175a35371b17575a3b193a387a187807391434371 1 7 (-38623278546706) box27689_13_gram99 box27689_13_gram100
private theorem box27689_13_gram98_checked : box27689_13_gram98.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram94_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram98_run box27689_13_gram98_left_eq box27689_13_gram98_right_eq box27689_13_gram99_checked box27689_13_gram100_checked

def box27689_13_gram94 : Tree 12 := .split 5 0xa087b193914343717031 3 7 (87082582046288) box27689_13_gram95 box27689_13_gram98
private theorem box27689_13_gram94_checked : box27689_13_gram94.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram82_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram94_run box27689_13_gram94_left_eq box27689_13_gram94_right_eq box27689_13_gram95_checked box27689_13_gram98_checked

def box27689_13_gram82 : Tree 12 := .split 1 0xb387 1 7 (-49564264991084) box27689_13_gram83 box27689_13_gram94
theorem box27689_13_gram82_checked : box27689_13_gram82.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram81_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram82_run box27689_13_gram82_left_eq box27689_13_gram82_right_eq box27689_13_gram83_checked box27689_13_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
