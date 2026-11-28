module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram636_right.bind (run row27686Orientation.signs 1 0xa931))).map Grid.toRows)
private def box27686_31_gram672_run0 : Option (Grid 12) := box27686_31_gram672_run0Rows.map Grid.ofRows
private theorem box27686_31_gram672_run0_eq : (box27686_31_gram636_right.bind (run row27686Orientation.signs 1 0xa931)) = box27686_31_gram672_run0 := by decide +kernel

private theorem box27686_31_gram672_run : box27686_31_gram636_right.bind (run row27686Orientation.signs 1 0xa931) = box27686_31_gram672_run0 :=
  box27686_31_gram672_run0_eq

private def box27686_31_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram672_run0 0 0 1 7 (-102241985475212) false).map Grid.toRows)
private def box27686_31_gram672_left : Option (Grid 12) := box27686_31_gram672_leftRows.map Grid.ofRows
private theorem box27686_31_gram672_left_eq : splitChild? row27686Orientation.signs box27686_31_gram672_run0 0 0 1 7 (-102241985475212) false = box27686_31_gram672_left := by decide +kernel

private def box27686_31_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram672_run0 0 0 1 7 (-102241985475212) true).map Grid.toRows)
private def box27686_31_gram672_right : Option (Grid 12) := box27686_31_gram672_rightRows.map Grid.ofRows
private theorem box27686_31_gram672_right_eq : splitChild? row27686Orientation.signs box27686_31_gram672_run0 0 0 1 7 (-102241985475212) true = box27686_31_gram672_right := by decide +kernel

private def box27686_31_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram672_left.bind (run row27686Orientation.signs 15 0x984080a3849380918471a04198318431403187a39143a471a37143717341))).map Grid.toRows)
private def box27686_31_gram673_run0 : Option (Grid 12) := box27686_31_gram673_run0Rows.map Grid.ofRows
private theorem box27686_31_gram673_run0_eq : (box27686_31_gram672_left.bind (run row27686Orientation.signs 15 0x984080a3849380918471a04198318431403187a39143a471a37143717341)) = box27686_31_gram673_run0 := by decide +kernel

private theorem box27686_31_gram673_run : box27686_31_gram672_left.bind (run row27686Orientation.signs 15 0x984080a3849380918471a04198318431403187a39143a471a37143717341) = box27686_31_gram673_run0 :=
  box27686_31_gram673_run0_eq

private def box27686_31_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram673_run0 0 0 3 7 (-34710270311569) false).map Grid.toRows)
private def box27686_31_gram673_left : Option (Grid 12) := box27686_31_gram673_leftRows.map Grid.ofRows
private theorem box27686_31_gram673_left_eq : splitChild? row27686Orientation.signs box27686_31_gram673_run0 0 0 3 7 (-34710270311569) false = box27686_31_gram673_left := by decide +kernel

private def box27686_31_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram673_run0 0 0 3 7 (-34710270311569) true).map Grid.toRows)
private def box27686_31_gram673_right : Option (Grid 12) := box27686_31_gram673_rightRows.map Grid.ofRows
private theorem box27686_31_gram673_right_eq : splitChild? row27686Orientation.signs box27686_31_gram673_run0 0 0 3 7 (-34710270311569) true = box27686_31_gram673_right := by decide +kernel

private theorem box27686_31_gram674_run : box27686_31_gram673_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram673_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram673_left

private def box27686_31_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram673_left 0 0 1 10 (149206815387192) false).map Grid.toRows)
private def box27686_31_gram674_left : Option (Grid 12) := box27686_31_gram674_leftRows.map Grid.ofRows
private theorem box27686_31_gram674_left_eq : splitChild? row27686Orientation.signs box27686_31_gram673_left 0 0 1 10 (149206815387192) false = box27686_31_gram674_left := by decide +kernel

private def box27686_31_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram673_left 0 0 1 10 (149206815387192) true).map Grid.toRows)
private def box27686_31_gram674_right : Option (Grid 12) := box27686_31_gram674_rightRows.map Grid.ofRows
private theorem box27686_31_gram674_right_eq : splitChild? row27686Orientation.signs box27686_31_gram673_left 0 0 1 10 (149206815387192) true = box27686_31_gram674_right := by decide +kernel

private theorem box27686_31_gram675_run : box27686_31_gram674_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram674_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram674_left

private def box27686_31_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram674_left 0 0 1 7 (-111152233181964) false).map Grid.toRows)
private def box27686_31_gram675_left : Option (Grid 12) := box27686_31_gram675_leftRows.map Grid.ofRows
private theorem box27686_31_gram675_left_eq : splitChild? row27686Orientation.signs box27686_31_gram674_left 0 0 1 7 (-111152233181964) false = box27686_31_gram675_left := by decide +kernel

private def box27686_31_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram674_left 0 0 1 7 (-111152233181964) true).map Grid.toRows)
private def box27686_31_gram675_right : Option (Grid 12) := box27686_31_gram675_rightRows.map Grid.ofRows
private theorem box27686_31_gram675_right_eq : splitChild? row27686Orientation.signs box27686_31_gram674_left 0 0 1 7 (-111152233181964) true = box27686_31_gram675_right := by decide +kernel

private def box27686_31_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram675_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_31_gram676_run0 : Option (Grid 12) := box27686_31_gram676_run0Rows.map Grid.ofRows
private theorem box27686_31_gram676_run0_eq : (box27686_31_gram675_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_31_gram676_run0 := by decide +kernel

private theorem box27686_31_gram676_run : box27686_31_gram675_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_31_gram676_run0 :=
  box27686_31_gram676_run0_eq

def box27686_31_gram676 : Tree 12 := .close 2 0x71434371
private theorem box27686_31_gram676_checked : box27686_31_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram675_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram676_run (by decide +kernel)

private def box27686_31_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram675_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_31_gram677_run0 : Option (Grid 12) := box27686_31_gram677_run0Rows.map Grid.ofRows
private theorem box27686_31_gram677_run0_eq : (box27686_31_gram675_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_31_gram677_run0 := by decide +kernel

private theorem box27686_31_gram677_run : box27686_31_gram675_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_31_gram677_run0 :=
  box27686_31_gram677_run0_eq

def box27686_31_gram677 : Tree 12 := .close 2 0x71434371
private theorem box27686_31_gram677_checked : box27686_31_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram675_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram677_run (by decide +kernel)

def box27686_31_gram675 : Tree 12 := .split 0 0x0 1 7 (-111152233181964) box27686_31_gram676 box27686_31_gram677
private theorem box27686_31_gram675_checked : box27686_31_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram674_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram675_run box27686_31_gram675_left_eq box27686_31_gram675_right_eq box27686_31_gram676_checked box27686_31_gram677_checked

private def box27686_31_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram674_right.bind (run row27686Orientation.signs 4 0x71434371734171a3))).map Grid.toRows)
private def box27686_31_gram678_run0 : Option (Grid 12) := box27686_31_gram678_run0Rows.map Grid.ofRows
private theorem box27686_31_gram678_run0_eq : (box27686_31_gram674_right.bind (run row27686Orientation.signs 4 0x71434371734171a3)) = box27686_31_gram678_run0 := by decide +kernel

private theorem box27686_31_gram678_run : box27686_31_gram674_right.bind (run row27686Orientation.signs 4 0x71434371734171a3) = box27686_31_gram678_run0 :=
  box27686_31_gram678_run0_eq

def box27686_31_gram678 : Tree 12 := .close 4 0x71434371734171a3
private theorem box27686_31_gram678_checked : box27686_31_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram674_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram678_run (by decide +kernel)

def box27686_31_gram674 : Tree 12 := .split 0 0x0 1 10 (149206815387192) box27686_31_gram675 box27686_31_gram678
private theorem box27686_31_gram674_checked : box27686_31_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram673_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram674_run box27686_31_gram674_left_eq box27686_31_gram674_right_eq box27686_31_gram675_checked box27686_31_gram678_checked

private def box27686_31_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram673_right.bind (run row27686Orientation.signs 4 0x97313270a0737031))).map Grid.toRows)
private def box27686_31_gram679_run0 : Option (Grid 12) := box27686_31_gram679_run0Rows.map Grid.ofRows
private theorem box27686_31_gram679_run0_eq : (box27686_31_gram673_right.bind (run row27686Orientation.signs 4 0x97313270a0737031)) = box27686_31_gram679_run0 := by decide +kernel

private theorem box27686_31_gram679_run : box27686_31_gram673_right.bind (run row27686Orientation.signs 4 0x97313270a0737031) = box27686_31_gram679_run0 :=
  box27686_31_gram679_run0_eq

private def box27686_31_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram679_run0 0 0 1 10 (149206815387192) false).map Grid.toRows)
private def box27686_31_gram679_left : Option (Grid 12) := box27686_31_gram679_leftRows.map Grid.ofRows
private theorem box27686_31_gram679_left_eq : splitChild? row27686Orientation.signs box27686_31_gram679_run0 0 0 1 10 (149206815387192) false = box27686_31_gram679_left := by decide +kernel

private def box27686_31_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram679_run0 0 0 1 10 (149206815387192) true).map Grid.toRows)
private def box27686_31_gram679_right : Option (Grid 12) := box27686_31_gram679_rightRows.map Grid.ofRows
private theorem box27686_31_gram679_right_eq : splitChild? row27686Orientation.signs box27686_31_gram679_run0 0 0 1 10 (149206815387192) true = box27686_31_gram679_right := by decide +kernel

private theorem box27686_31_gram680_run : box27686_31_gram679_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram679_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram679_left

private def box27686_31_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram679_left 0 0 1 7 (-111152233181964) false).map Grid.toRows)
private def box27686_31_gram680_left : Option (Grid 12) := box27686_31_gram680_leftRows.map Grid.ofRows
private theorem box27686_31_gram680_left_eq : splitChild? row27686Orientation.signs box27686_31_gram679_left 0 0 1 7 (-111152233181964) false = box27686_31_gram680_left := by decide +kernel

private def box27686_31_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram679_left 0 0 1 7 (-111152233181964) true).map Grid.toRows)
private def box27686_31_gram680_right : Option (Grid 12) := box27686_31_gram680_rightRows.map Grid.ofRows
private theorem box27686_31_gram680_right_eq : splitChild? row27686Orientation.signs box27686_31_gram679_left 0 0 1 7 (-111152233181964) true = box27686_31_gram680_right := by decide +kernel

private def box27686_31_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram680_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5ba93b573b732b321b1a5b265b573b173b732b3a9a9b8b7a8b265b5738173ba81b781a940b7a8b398b1988793b193ba8390839873527391738173537180419740b39875a380a3879384939873217390435371a04140313270974087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram681_run0 : Option (Grid 12) := box27686_31_gram681_run0Rows.map Grid.ofRows
private theorem box27686_31_gram681_run0_eq : (box27686_31_gram680_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5ba93b573b732b321b1a5b265b573b173b732b3a9a9b8b7a8b265b5738173ba81b781a940b7a8b398b1988793b193ba8390839873527391738173537180419740b39875a380a3879384939873217390435371a04140313270974087a375a1a471a37143717031)) = box27686_31_gram681_run0 := by decide +kernel

private def box27686_31_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram681_run0.bind (run row27686Orientation.signs 23 0x803181b991b8b1a5ba93b573b732b321b1a5b265b573b173b732b3a9a9b8b7a8b265b5738173ba81b781a940b7a8))).map Grid.toRows)
private def box27686_31_gram681_run32 : Option (Grid 12) := box27686_31_gram681_run32Rows.map Grid.ofRows
private theorem box27686_31_gram681_run32_eq : (box27686_31_gram681_run0.bind (run row27686Orientation.signs 23 0x803181b991b8b1a5ba93b573b732b321b1a5b265b573b173b732b3a9a9b8b7a8b265b5738173ba81b781a940b7a8)) = box27686_31_gram681_run32 := by decide +kernel

private theorem box27686_31_gram681_run : box27686_31_gram680_left.bind (run row27686Orientation.signs 55 0x803181b991b8b1a5ba93b573b732b321b1a5b265b573b173b732b3a9a9b8b7a8b265b5738173ba81b781a940b7a8b398b1988793b193ba8390839873527391738173537180419740b39875a380a3879384939873217390435371a04140313270974087a375a1a471a37143717031) = box27686_31_gram681_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x803181b991b8b1a5ba93b573b732b321b1a5b265b573b173b732b3a9a9b8b7a8b265b5738173ba81b781a940b7a8b398b1988793b193ba8390839873527391738173537180419740b39875a380a3879384939873217390435371a04140313270974087a375a1a471a37143717031 box27686_31_gram681_run0_eq (box27686_31_gram681_run32_eq)

def box27686_31_gram681 : Tree 12 := .close 55 0x803181b991b8b1a5ba93b573b732b321b1a5b265b573b173b732b3a9a9b8b7a8b265b5738173ba81b781a940b7a8b398b1988793b193ba8390839873527391738173537180419740b39875a380a3879384939873217390435371a04140313270974087a375a1a471a37143717031
private theorem box27686_31_gram681_checked : box27686_31_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram680_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram681_run (by decide +kernel)

private def box27686_31_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram680_right.bind (run row27686Orientation.signs 32 0x857487a38493758375639853765363527632a371734185b963b943b995b65296b37596a392a3b793b573a65363b9a9b8b7a8b375b573b79296a1973192a0ba90a9409140b0a8b265b06592a390a3b573b792a9b8b7a861a5b26592a3b573a65363526052ba81b7818571503192a0a940a6206320b398b198b79490a38793b193987395735273917381736052537150419731a94097409140b39875a390a387939873a2739273527354715371a041503140313270a940974087a3a983a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram682_run0 : Option (Grid 12) := box27686_31_gram682_run0Rows.map Grid.ofRows
private theorem box27686_31_gram682_run0_eq : (box27686_31_gram680_right.bind (run row27686Orientation.signs 32 0x857487a38493758375639853765363527632a371734185b963b943b995b65296b37596a392a3b793b573a65363b9a9b8b7a8b375b573b79296a1973192a0ba90a9409140b0a8b265b06592a390a3b573b792a9b8b7a861a5b26592a3b573a65363526052ba81b7818571503192a0a940a6206320b398b198b79490a38793b193987395735273917381736052537150419731a94097409140b39875a390a387939873a2739273527354715371a041503140313270a940974087a3a983a07375a1a471a371537143717031)) = box27686_31_gram682_run0 := by decide +kernel

private def box27686_31_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram682_run0.bind (run row27686Orientation.signs 32 0x857487a38493758375639853765363527632a371734185b963b943b995b65296b37596a392a3b793b573a65363b9a9b8b7a8b375b573b79296a1973192a0ba90a9409140b0a8b265b06592a390a3b573b792a9b8b7a861a5b26592a3b573a65363526052ba81b7818571503192a0a940a6206320b398b198b79490a38793b19398739573527391738173))).map Grid.toRows)
private def box27686_31_gram682_run32 : Option (Grid 12) := box27686_31_gram682_run32Rows.map Grid.ofRows
private theorem box27686_31_gram682_run32_eq : (box27686_31_gram682_run0.bind (run row27686Orientation.signs 32 0x857487a38493758375639853765363527632a371734185b963b943b995b65296b37596a392a3b793b573a65363b9a9b8b7a8b375b573b79296a1973192a0ba90a9409140b0a8b265b06592a390a3b573b792a9b8b7a861a5b26592a3b573a65363526052ba81b7818571503192a0a940a6206320b398b198b79490a38793b19398739573527391738173)) = box27686_31_gram682_run32 := by decide +kernel

private def box27686_31_gram682_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram682_run32.bind (run row27686Orientation.signs 32 0x857487a38493758375639853765363527632a371734185b963b943b995b65296b37596a392a3b793b573a65363b9a9b8b7a8b375b573b79296a1973192a0ba90a9409140b0a8b265b065))).map Grid.toRows)
private def box27686_31_gram682_run64 : Option (Grid 12) := box27686_31_gram682_run64Rows.map Grid.ofRows
private theorem box27686_31_gram682_run64_eq : (box27686_31_gram682_run32.bind (run row27686Orientation.signs 32 0x857487a38493758375639853765363527632a371734185b963b943b995b65296b37596a392a3b793b573a65363b9a9b8b7a8b375b573b79296a1973192a0ba90a9409140b0a8b265b065)) = box27686_31_gram682_run64 := by decide +kernel

private def box27686_31_gram682_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram682_run64.bind (run row27686Orientation.signs 5 0x857487a3849375837563))).map Grid.toRows)
private def box27686_31_gram682_run96 : Option (Grid 12) := box27686_31_gram682_run96Rows.map Grid.ofRows
private theorem box27686_31_gram682_run96_eq : (box27686_31_gram682_run64.bind (run row27686Orientation.signs 5 0x857487a3849375837563)) = box27686_31_gram682_run96 := by decide +kernel

private theorem box27686_31_gram682_run : box27686_31_gram680_right.bind (run row27686Orientation.signs 101 0x857487a38493758375639853765363527632a371734185b963b943b995b65296b37596a392a3b793b573a65363b9a9b8b7a8b375b573b79296a1973192a0ba90a9409140b0a8b265b06592a390a3b573b792a9b8b7a861a5b26592a3b573a65363526052ba81b7818571503192a0a940a6206320b398b198b79490a38793b193987395735273917381736052537150419731a94097409140b39875a390a387939873a2739273527354715371a041503140313270a940974087a3a983a07375a1a471a371537143717031) = box27686_31_gram682_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0x857487a38493758375639853765363527632a371734185b963b943b995b65296b37596a392a3b793b573a65363b9a9b8b7a8b375b573b79296a1973192a0ba90a9409140b0a8b265b06592a390a3b573b792a9b8b7a861a5b26592a3b573a65363526052ba81b7818571503192a0a940a6206320b398b198b79490a38793b193987395735273917381736052537150419731a94097409140b39875a390a387939873a2739273527354715371a041503140313270a940974087a3a983a07375a1a471a371537143717031 box27686_31_gram682_run0_eq (run_from_eq row27686Orientation.signs 32 37 0x857487a38493758375639853765363527632a371734185b963b943b995b65296b37596a392a3b793b573a65363b9a9b8b7a8b375b573b79296a1973192a0ba90a9409140b0a8b265b06592a390a3b573b792a9b8b7a861a5b26592a3b573a65363526052ba81b7818571503192a0a940a6206320b398b198b79490a38793b19398739573527391738173 box27686_31_gram682_run32_eq (run_from_eq row27686Orientation.signs 32 5 0x857487a38493758375639853765363527632a371734185b963b943b995b65296b37596a392a3b793b573a65363b9a9b8b7a8b375b573b79296a1973192a0ba90a9409140b0a8b265b065 box27686_31_gram682_run64_eq (box27686_31_gram682_run96_eq)))

def box27686_31_gram682 : Tree 12 := .close 101 0x857487a38493758375639853765363527632a371734185b963b943b995b65296b37596a392a3b793b573a65363b9a9b8b7a8b375b573b79296a1973192a0ba90a9409140b0a8b265b06592a390a3b573b792a9b8b7a861a5b26592a3b573a65363526052ba81b7818571503192a0a940a6206320b398b198b79490a38793b193987395735273917381736052537150419731a94097409140b39875a390a387939873a2739273527354715371a041503140313270a940974087a3a983a07375a1a471a371537143717031
private theorem box27686_31_gram682_checked : box27686_31_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram680_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram682_run (by decide +kernel)

def box27686_31_gram680 : Tree 12 := .split 0 0x0 1 7 (-111152233181964) box27686_31_gram681 box27686_31_gram682
private theorem box27686_31_gram680_checked : box27686_31_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram679_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram680_run box27686_31_gram680_left_eq box27686_31_gram680_right_eq box27686_31_gram681_checked box27686_31_gram682_checked

private def box27686_31_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram679_right.bind (run row27686Orientation.signs 16 0x32a0a940b3989873a27387a187a381a39783a341a031974087a375a1a471a371))).map Grid.toRows)
private def box27686_31_gram683_run0 : Option (Grid 12) := box27686_31_gram683_run0Rows.map Grid.ofRows
private theorem box27686_31_gram683_run0_eq : (box27686_31_gram679_right.bind (run row27686Orientation.signs 16 0x32a0a940b3989873a27387a187a381a39783a341a031974087a375a1a471a371)) = box27686_31_gram683_run0 := by decide +kernel

private theorem box27686_31_gram683_run : box27686_31_gram679_right.bind (run row27686Orientation.signs 16 0x32a0a940b3989873a27387a187a381a39783a341a031974087a375a1a471a371) = box27686_31_gram683_run0 :=
  box27686_31_gram683_run0_eq

private def box27686_31_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram683_run0 0 0 1 7 (-111152233181964) false).map Grid.toRows)
private def box27686_31_gram683_left : Option (Grid 12) := box27686_31_gram683_leftRows.map Grid.ofRows
private theorem box27686_31_gram683_left_eq : splitChild? row27686Orientation.signs box27686_31_gram683_run0 0 0 1 7 (-111152233181964) false = box27686_31_gram683_left := by decide +kernel

private def box27686_31_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram683_run0 0 0 1 7 (-111152233181964) true).map Grid.toRows)
private def box27686_31_gram683_right : Option (Grid 12) := box27686_31_gram683_rightRows.map Grid.ofRows
private theorem box27686_31_gram683_right_eq : splitChild? row27686Orientation.signs box27686_31_gram683_run0 0 0 1 7 (-111152233181964) true = box27686_31_gram683_right := by decide +kernel

private def box27686_31_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram683_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5b573b732ba81b3a9a9b8b7a8b198b2659873b57352739173ba81b781537132a0a9409740b7a8b398b19890a380a38793b193ba839873a04140313270a9409740b3a887a375a381a390a3a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram684_run0 : Option (Grid 12) := box27686_31_gram684_run0Rows.map Grid.ofRows
private theorem box27686_31_gram684_run0_eq : (box27686_31_gram683_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5b573b732ba81b3a9a9b8b7a8b198b2659873b57352739173ba81b781537132a0a9409740b7a8b398b19890a380a38793b193ba839873a04140313270a9409740b3a887a375a381a390a3a471a371537143717031)) = box27686_31_gram684_run0 := by decide +kernel

private def box27686_31_gram684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram684_run0.bind (run row27686Orientation.signs 14 0x803181b991b8b1a5b573b732ba81b3a9a9b8b7a8b198b2659873b573))).map Grid.toRows)
private def box27686_31_gram684_run32 : Option (Grid 12) := box27686_31_gram684_run32Rows.map Grid.ofRows
private theorem box27686_31_gram684_run32_eq : (box27686_31_gram684_run0.bind (run row27686Orientation.signs 14 0x803181b991b8b1a5b573b732ba81b3a9a9b8b7a8b198b2659873b573)) = box27686_31_gram684_run32 := by decide +kernel

private theorem box27686_31_gram684_run : box27686_31_gram683_left.bind (run row27686Orientation.signs 46 0x803181b991b8b1a5b573b732ba81b3a9a9b8b7a8b198b2659873b57352739173ba81b781537132a0a9409740b7a8b398b19890a380a38793b193ba839873a04140313270a9409740b3a887a375a381a390a3a471a371537143717031) = box27686_31_gram684_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x803181b991b8b1a5b573b732ba81b3a9a9b8b7a8b198b2659873b57352739173ba81b781537132a0a9409740b7a8b398b19890a380a38793b193ba839873a04140313270a9409740b3a887a375a381a390a3a471a371537143717031 box27686_31_gram684_run0_eq (box27686_31_gram684_run32_eq)

def box27686_31_gram684 : Tree 12 := .close 46 0x803181b991b8b1a5b573b732ba81b3a9a9b8b7a8b198b2659873b57352739173ba81b781537132a0a9409740b7a8b398b19890a380a38793b193ba839873a04140313270a9409740b3a887a375a381a390a3a471a371537143717031
private theorem box27686_31_gram684_checked : box27686_31_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram683_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram684_run (by decide +kernel)

private def box27686_31_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram683_right.bind (run row27686Orientation.signs 32 0xb795b78585b4b57385738753b56295629652b261962192a0b790b490961085b9a9b895b8b7a8b2a8b398b19861a5b375b175b065b7a321a3b0a390a3b7939873b57395738573a2738273527391732173a65360a2b7926352605282a1ba8154715371504192a032a0a94097406320b7a8b398b198b098b265b184b08475a390a380a3b493b193ba83b0839873b573a273527391732173605287a18571847154715371a0315031403192703270a9409740b7a8b3a887a375a381a390a38493ba83a983b7835273a07387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram685_run0 : Option (Grid 12) := box27686_31_gram685_run0Rows.map Grid.ofRows
private theorem box27686_31_gram685_run0_eq : (box27686_31_gram683_right.bind (run row27686Orientation.signs 32 0xb795b78585b4b57385738753b56295629652b261962192a0b790b490961085b9a9b895b8b7a8b2a8b398b19861a5b375b175b065b7a321a3b0a390a3b7939873b57395738573a2738273527391732173a65360a2b7926352605282a1ba8154715371504192a032a0a94097406320b7a8b398b198b098b265b184b08475a390a380a3b493b193ba83b0839873b573a273527391732173605287a18571847154715371a0315031403192703270a9409740b7a8b3a887a375a381a390a38493ba83a983b7835273a07387a175a1a471a371537143717031)) = box27686_31_gram685_run0 := by decide +kernel

private def box27686_31_gram685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram685_run0.bind (run row27686Orientation.signs 32 0xb795b78585b4b57385738753b56295629652b261962192a0b790b490961085b9a9b895b8b7a8b2a8b398b19861a5b375b175b065b7a321a3b0a390a3b7939873b57395738573a2738273527391732173a65360a2b7926352605282a1ba8154715371504192a032a0a94097406320b7a8b398b198b098b265b184b08475a390a380a3b493b193ba83b0839873b573a273527391732173))).map Grid.toRows)
private def box27686_31_gram685_run32 : Option (Grid 12) := box27686_31_gram685_run32Rows.map Grid.ofRows
private theorem box27686_31_gram685_run32_eq : (box27686_31_gram685_run0.bind (run row27686Orientation.signs 32 0xb795b78585b4b57385738753b56295629652b261962192a0b790b490961085b9a9b895b8b7a8b2a8b398b19861a5b375b175b065b7a321a3b0a390a3b7939873b57395738573a2738273527391732173a65360a2b7926352605282a1ba8154715371504192a032a0a94097406320b7a8b398b198b098b265b184b08475a390a380a3b493b193ba83b0839873b573a273527391732173)) = box27686_31_gram685_run32 := by decide +kernel

private def box27686_31_gram685_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram685_run32.bind (run row27686Orientation.signs 32 0xb795b78585b4b57385738753b56295629652b261962192a0b790b490961085b9a9b895b8b7a8b2a8b398b19861a5b375b175b065b7a321a3b0a390a3b7939873b57395738573a2738273527391732173a65360a2b792))).map Grid.toRows)
private def box27686_31_gram685_run64 : Option (Grid 12) := box27686_31_gram685_run64Rows.map Grid.ofRows
private theorem box27686_31_gram685_run64_eq : (box27686_31_gram685_run32.bind (run row27686Orientation.signs 32 0xb795b78585b4b57385738753b56295629652b261962192a0b790b490961085b9a9b895b8b7a8b2a8b398b19861a5b375b175b065b7a321a3b0a390a3b7939873b57395738573a2738273527391732173a65360a2b792)) = box27686_31_gram685_run64 := by decide +kernel

private def box27686_31_gram685_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram685_run64.bind (run row27686Orientation.signs 11 0xb795b78585b4b57385738753b56295629652b2619621))).map Grid.toRows)
private def box27686_31_gram685_run96 : Option (Grid 12) := box27686_31_gram685_run96Rows.map Grid.ofRows
private theorem box27686_31_gram685_run96_eq : (box27686_31_gram685_run64.bind (run row27686Orientation.signs 11 0xb795b78585b4b57385738753b56295629652b2619621)) = box27686_31_gram685_run96 := by decide +kernel

private theorem box27686_31_gram685_run : box27686_31_gram683_right.bind (run row27686Orientation.signs 107 0xb795b78585b4b57385738753b56295629652b261962192a0b790b490961085b9a9b895b8b7a8b2a8b398b19861a5b375b175b065b7a321a3b0a390a3b7939873b57395738573a2738273527391732173a65360a2b7926352605282a1ba8154715371504192a032a0a94097406320b7a8b398b198b098b265b184b08475a390a380a3b493b193ba83b0839873b573a273527391732173605287a18571847154715371a0315031403192703270a9409740b7a8b3a887a375a381a390a38493ba83a983b7835273a07387a175a1a471a371537143717031) = box27686_31_gram685_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0xb795b78585b4b57385738753b56295629652b261962192a0b790b490961085b9a9b895b8b7a8b2a8b398b19861a5b375b175b065b7a321a3b0a390a3b7939873b57395738573a2738273527391732173a65360a2b7926352605282a1ba8154715371504192a032a0a94097406320b7a8b398b198b098b265b184b08475a390a380a3b493b193ba83b0839873b573a273527391732173605287a18571847154715371a0315031403192703270a9409740b7a8b3a887a375a381a390a38493ba83a983b7835273a07387a175a1a471a371537143717031 box27686_31_gram685_run0_eq (run_from_eq row27686Orientation.signs 32 43 0xb795b78585b4b57385738753b56295629652b261962192a0b790b490961085b9a9b895b8b7a8b2a8b398b19861a5b375b175b065b7a321a3b0a390a3b7939873b57395738573a2738273527391732173a65360a2b7926352605282a1ba8154715371504192a032a0a94097406320b7a8b398b198b098b265b184b08475a390a380a3b493b193ba83b0839873b573a273527391732173 box27686_31_gram685_run32_eq (run_from_eq row27686Orientation.signs 32 11 0xb795b78585b4b57385738753b56295629652b261962192a0b790b490961085b9a9b895b8b7a8b2a8b398b19861a5b375b175b065b7a321a3b0a390a3b7939873b57395738573a2738273527391732173a65360a2b792 box27686_31_gram685_run64_eq (box27686_31_gram685_run96_eq)))

def box27686_31_gram685 : Tree 12 := .close 107 0xb795b78585b4b57385738753b56295629652b261962192a0b790b490961085b9a9b895b8b7a8b2a8b398b19861a5b375b175b065b7a321a3b0a390a3b7939873b57395738573a2738273527391732173a65360a2b7926352605282a1ba8154715371504192a032a0a94097406320b7a8b398b198b098b265b184b08475a390a380a3b493b193ba83b0839873b573a273527391732173605287a18571847154715371a0315031403192703270a9409740b7a8b3a887a375a381a390a38493ba83a983b7835273a07387a175a1a471a371537143717031
private theorem box27686_31_gram685_checked : box27686_31_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram683_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram685_run (by decide +kernel)

def box27686_31_gram683 : Tree 12 := .split 16 0x32a0a940b3989873a27387a187a381a39783a341a031974087a375a1a471a371 1 7 (-111152233181964) box27686_31_gram684 box27686_31_gram685
private theorem box27686_31_gram683_checked : box27686_31_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram679_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram683_run box27686_31_gram683_left_eq box27686_31_gram683_right_eq box27686_31_gram684_checked box27686_31_gram685_checked

def box27686_31_gram679 : Tree 12 := .split 4 0x97313270a0737031 1 10 (149206815387192) box27686_31_gram680 box27686_31_gram683
private theorem box27686_31_gram679_checked : box27686_31_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram673_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram679_run box27686_31_gram679_left_eq box27686_31_gram679_right_eq box27686_31_gram680_checked box27686_31_gram683_checked

def box27686_31_gram673 : Tree 12 := .split 15 0x984080a3849380918471a04198318431403187a39143a471a37143717341 3 7 (-34710270311569) box27686_31_gram674 box27686_31_gram679
private theorem box27686_31_gram673_checked : box27686_31_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram672_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram673_run box27686_31_gram673_left_eq box27686_31_gram673_right_eq box27686_31_gram674_checked box27686_31_gram679_checked

private def box27686_31_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram672_right.bind (run row27686Orientation.signs 23 0x8493984080a3928382738073847153718431a031703150314031327087a3914387a175a1a3715371437173417031))).map Grid.toRows)
private def box27686_31_gram686_run0 : Option (Grid 12) := box27686_31_gram686_run0Rows.map Grid.ofRows
private theorem box27686_31_gram686_run0_eq : (box27686_31_gram672_right.bind (run row27686Orientation.signs 23 0x8493984080a3928382738073847153718431a031703150314031327087a3914387a175a1a3715371437173417031)) = box27686_31_gram686_run0 := by decide +kernel

private theorem box27686_31_gram686_run : box27686_31_gram672_right.bind (run row27686Orientation.signs 23 0x8493984080a3928382738073847153718431a031703150314031327087a3914387a175a1a3715371437173417031) = box27686_31_gram686_run0 :=
  box27686_31_gram686_run0_eq

private def box27686_31_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram686_run0 0 0 3 7 (-35596339593504) false).map Grid.toRows)
private def box27686_31_gram686_left : Option (Grid 12) := box27686_31_gram686_leftRows.map Grid.ofRows
private theorem box27686_31_gram686_left_eq : splitChild? row27686Orientation.signs box27686_31_gram686_run0 0 0 3 7 (-35596339593504) false = box27686_31_gram686_left := by decide +kernel

private def box27686_31_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram686_run0 0 0 3 7 (-35596339593504) true).map Grid.toRows)
private def box27686_31_gram686_right : Option (Grid 12) := box27686_31_gram686_rightRows.map Grid.ofRows
private theorem box27686_31_gram686_right_eq : splitChild? row27686Orientation.signs box27686_31_gram686_run0 0 0 3 7 (-35596339593504) true = box27686_31_gram686_right := by decide +kernel

private def box27686_31_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram686_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_31_gram687_run0 : Option (Grid 12) := box27686_31_gram687_run0Rows.map Grid.ofRows
private theorem box27686_31_gram687_run0_eq : (box27686_31_gram686_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_31_gram687_run0 := by decide +kernel

private theorem box27686_31_gram687_run : box27686_31_gram686_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_31_gram687_run0 :=
  box27686_31_gram687_run0_eq

def box27686_31_gram687 : Tree 12 := .close 2 0x31744371
private theorem box27686_31_gram687_checked : box27686_31_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram686_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram687_run (by decide +kernel)

private def box27686_31_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram686_right.bind (run row27686Orientation.signs 13 0xa273527332a0a27332a0a27332a09840a273a073a37170313270))).map Grid.toRows)
private def box27686_31_gram688_run0 : Option (Grid 12) := box27686_31_gram688_run0Rows.map Grid.ofRows
private theorem box27686_31_gram688_run0_eq : (box27686_31_gram686_right.bind (run row27686Orientation.signs 13 0xa273527332a0a27332a0a27332a09840a273a073a37170313270)) = box27686_31_gram688_run0 := by decide +kernel

private theorem box27686_31_gram688_run : box27686_31_gram686_right.bind (run row27686Orientation.signs 13 0xa273527332a0a27332a0a27332a09840a273a073a37170313270) = box27686_31_gram688_run0 :=
  box27686_31_gram688_run0_eq

private def box27686_31_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram688_run0 0 0 1 10 (149206815387192) false).map Grid.toRows)
private def box27686_31_gram688_left : Option (Grid 12) := box27686_31_gram688_leftRows.map Grid.ofRows
private theorem box27686_31_gram688_left_eq : splitChild? row27686Orientation.signs box27686_31_gram688_run0 0 0 1 10 (149206815387192) false = box27686_31_gram688_left := by decide +kernel

private def box27686_31_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram688_run0 0 0 1 10 (149206815387192) true).map Grid.toRows)
private def box27686_31_gram688_right : Option (Grid 12) := box27686_31_gram688_rightRows.map Grid.ofRows
private theorem box27686_31_gram688_right_eq : splitChild? row27686Orientation.signs box27686_31_gram688_run0 0 0 1 10 (149206815387192) true = box27686_31_gram688_right := by decide +kernel

private def box27686_31_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram688_left.bind (run row27686Orientation.signs 5 0x63206052527375a1a031))).map Grid.toRows)
private def box27686_31_gram689_run0 : Option (Grid 12) := box27686_31_gram689_run0Rows.map Grid.ofRows
private theorem box27686_31_gram689_run0_eq : (box27686_31_gram688_left.bind (run row27686Orientation.signs 5 0x63206052527375a1a031)) = box27686_31_gram689_run0 := by decide +kernel

private theorem box27686_31_gram689_run : box27686_31_gram688_left.bind (run row27686Orientation.signs 5 0x63206052527375a1a031) = box27686_31_gram689_run0 :=
  box27686_31_gram689_run0_eq

private def box27686_31_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram689_run0 0 0 1 7 (-93331737768461) false).map Grid.toRows)
private def box27686_31_gram689_left : Option (Grid 12) := box27686_31_gram689_leftRows.map Grid.ofRows
private theorem box27686_31_gram689_left_eq : splitChild? row27686Orientation.signs box27686_31_gram689_run0 0 0 1 7 (-93331737768461) false = box27686_31_gram689_left := by decide +kernel

private def box27686_31_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram689_run0 0 0 1 7 (-93331737768461) true).map Grid.toRows)
private def box27686_31_gram689_right : Option (Grid 12) := box27686_31_gram689_rightRows.map Grid.ofRows
private theorem box27686_31_gram689_right_eq : splitChild? row27686Orientation.signs box27686_31_gram689_run0 0 0 1 7 (-93331737768461) true = box27686_31_gram689_right := by decide +kernel

private def box27686_31_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram689_left.bind (run row27686Orientation.signs 32 0x219696a591a561a5a695a96592659574917492a3a6932173a9539753635232a095b6529692a3b573a27352739652b78132a0b19895b6529696a392a3b193b573a27352738173a65363529571637132a0a94091409610b39861a5a675b79490a3b78398739573a273527391736052763287a19571973132a0a94097409140b39890a39873a2735273a65363527051a041503140313270a9409740b3a887a35273a07375a1a4715471a371537143719741703132a0))).map Grid.toRows)
private def box27686_31_gram690_run0 : Option (Grid 12) := box27686_31_gram690_run0Rows.map Grid.ofRows
private theorem box27686_31_gram690_run0_eq : (box27686_31_gram689_left.bind (run row27686Orientation.signs 32 0x219696a591a561a5a695a96592659574917492a3a6932173a9539753635232a095b6529692a3b573a27352739652b78132a0b19895b6529696a392a3b193b573a27352738173a65363529571637132a0a94091409610b39861a5a675b79490a3b78398739573a273527391736052763287a19571973132a0a94097409140b39890a39873a2735273a65363527051a041503140313270a9409740b3a887a35273a07375a1a4715471a371537143719741703132a0)) = box27686_31_gram690_run0 := by decide +kernel

private def box27686_31_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram690_run0.bind (run row27686Orientation.signs 32 0x219696a591a561a5a695a96592659574917492a3a6932173a9539753635232a095b6529692a3b573a27352739652b78132a0b19895b6529696a392a3b193b573a27352738173a65363529571637132a0a94091409610b39861a5a675b79490a3b78398739573a273527391736052763287a19571))).map Grid.toRows)
private def box27686_31_gram690_run32 : Option (Grid 12) := box27686_31_gram690_run32Rows.map Grid.ofRows
private theorem box27686_31_gram690_run32_eq : (box27686_31_gram690_run0.bind (run row27686Orientation.signs 32 0x219696a591a561a5a695a96592659574917492a3a6932173a9539753635232a095b6529692a3b573a27352739652b78132a0b19895b6529696a392a3b193b573a27352738173a65363529571637132a0a94091409610b39861a5a675b79490a3b78398739573a273527391736052763287a19571)) = box27686_31_gram690_run32 := by decide +kernel

private def box27686_31_gram690_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram690_run32.bind (run row27686Orientation.signs 26 0x219696a591a561a5a695a96592659574917492a3a6932173a9539753635232a095b6529692a3b573a27352739652b78132a0b198))).map Grid.toRows)
private def box27686_31_gram690_run64 : Option (Grid 12) := box27686_31_gram690_run64Rows.map Grid.ofRows
private theorem box27686_31_gram690_run64_eq : (box27686_31_gram690_run32.bind (run row27686Orientation.signs 26 0x219696a591a561a5a695a96592659574917492a3a6932173a9539753635232a095b6529692a3b573a27352739652b78132a0b198)) = box27686_31_gram690_run64 := by decide +kernel

private theorem box27686_31_gram690_run : box27686_31_gram689_left.bind (run row27686Orientation.signs 90 0x219696a591a561a5a695a96592659574917492a3a6932173a9539753635232a095b6529692a3b573a27352739652b78132a0b19895b6529696a392a3b193b573a27352738173a65363529571637132a0a94091409610b39861a5a675b79490a3b78398739573a273527391736052763287a19571973132a0a94097409140b39890a39873a2735273a65363527051a041503140313270a9409740b3a887a35273a07375a1a4715471a371537143719741703132a0) = box27686_31_gram690_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x219696a591a561a5a695a96592659574917492a3a6932173a9539753635232a095b6529692a3b573a27352739652b78132a0b19895b6529696a392a3b193b573a27352738173a65363529571637132a0a94091409610b39861a5a675b79490a3b78398739573a273527391736052763287a19571973132a0a94097409140b39890a39873a2735273a65363527051a041503140313270a9409740b3a887a35273a07375a1a4715471a371537143719741703132a0 box27686_31_gram690_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x219696a591a561a5a695a96592659574917492a3a6932173a9539753635232a095b6529692a3b573a27352739652b78132a0b19895b6529696a392a3b193b573a27352738173a65363529571637132a0a94091409610b39861a5a675b79490a3b78398739573a273527391736052763287a19571 box27686_31_gram690_run32_eq (box27686_31_gram690_run64_eq))

def box27686_31_gram690 : Tree 12 := .close 90 0x219696a591a561a5a695a96592659574917492a3a6932173a9539753635232a095b6529692a3b573a27352739652b78132a0b19895b6529696a392a3b193b573a27352738173a65363529571637132a0a94091409610b39861a5a675b79490a3b78398739573a273527391736052763287a19571973132a0a94097409140b39890a39873a2735273a65363527051a041503140313270a9409740b3a887a35273a07375a1a4715471a371537143719741703132a0
private theorem box27686_31_gram690_checked : box27686_31_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram689_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram690_run (by decide +kernel)

private def box27686_31_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram689_right.bind (run row27686Orientation.signs 32 0x549395629652529696a5a67592a3a6939573a273527395626352962192a032a0a94097409140961061a521a390a3a27352732173a6536352605254719731a0315031403132a0a940a2735273a073914375a1a471a37153714371703132a0))).map Grid.toRows)
private def box27686_31_gram691_run0 : Option (Grid 12) := box27686_31_gram691_run0Rows.map Grid.ofRows
private theorem box27686_31_gram691_run0_eq : (box27686_31_gram689_right.bind (run row27686Orientation.signs 32 0x549395629652529696a5a67592a3a6939573a273527395626352962192a032a0a94097409140961061a521a390a3a27352732173a6536352605254719731a0315031403132a0a940a2735273a073914375a1a471a37153714371703132a0)) = box27686_31_gram691_run0 := by decide +kernel

private def box27686_31_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram691_run0.bind (run row27686Orientation.signs 15 0x549395629652529696a5a67592a3a6939573a273527395626352962192a0))).map Grid.toRows)
private def box27686_31_gram691_run32 : Option (Grid 12) := box27686_31_gram691_run32Rows.map Grid.ofRows
private theorem box27686_31_gram691_run32_eq : (box27686_31_gram691_run0.bind (run row27686Orientation.signs 15 0x549395629652529696a5a67592a3a6939573a273527395626352962192a0)) = box27686_31_gram691_run32 := by decide +kernel

private theorem box27686_31_gram691_run : box27686_31_gram689_right.bind (run row27686Orientation.signs 47 0x549395629652529696a5a67592a3a6939573a273527395626352962192a032a0a94097409140961061a521a390a3a27352732173a6536352605254719731a0315031403132a0a940a2735273a073914375a1a471a37153714371703132a0) = box27686_31_gram691_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x549395629652529696a5a67592a3a6939573a273527395626352962192a032a0a94097409140961061a521a390a3a27352732173a6536352605254719731a0315031403132a0a940a2735273a073914375a1a471a37153714371703132a0 box27686_31_gram691_run0_eq (box27686_31_gram691_run32_eq)

def box27686_31_gram691 : Tree 12 := .close 47 0x549395629652529696a5a67592a3a6939573a273527395626352962192a032a0a94097409140961061a521a390a3a27352732173a6536352605254719731a0315031403132a0a940a2735273a073914375a1a471a37153714371703132a0
private theorem box27686_31_gram691_checked : box27686_31_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram689_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram691_run (by decide +kernel)

def box27686_31_gram689 : Tree 12 := .split 5 0x63206052527375a1a031 1 7 (-93331737768461) box27686_31_gram690 box27686_31_gram691
private theorem box27686_31_gram689_checked : box27686_31_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram688_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram689_run box27686_31_gram689_left_eq box27686_31_gram689_right_eq box27686_31_gram690_checked box27686_31_gram691_checked

private def box27686_31_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram688_right.bind (run row27686Orientation.signs 32 0x926596a392a35273a653a94395436352964275a164a1a471a37163715371437192a042a032a06450a940632042a764a5a67571a390a350a3a983a2735273a173a07360a2605275a154a173a1a471a371a931a431a03132a0))).map Grid.toRows)
private def box27686_31_gram692_run0 : Option (Grid 12) := box27686_31_gram692_run0Rows.map Grid.ofRows
private theorem box27686_31_gram692_run0_eq : (box27686_31_gram688_right.bind (run row27686Orientation.signs 32 0x926596a392a35273a653a94395436352964275a164a1a471a37163715371437192a042a032a06450a940632042a764a5a67571a390a350a3a983a2735273a173a07360a2605275a154a173a1a471a371a931a431a03132a0)) = box27686_31_gram692_run0 := by decide +kernel

private def box27686_31_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram692_run0.bind (run row27686Orientation.signs 12 0x926596a392a35273a653a94395436352964275a164a1a471))).map Grid.toRows)
private def box27686_31_gram692_run32 : Option (Grid 12) := box27686_31_gram692_run32Rows.map Grid.ofRows
private theorem box27686_31_gram692_run32_eq : (box27686_31_gram692_run0.bind (run row27686Orientation.signs 12 0x926596a392a35273a653a94395436352964275a164a1a471)) = box27686_31_gram692_run32 := by decide +kernel

private theorem box27686_31_gram692_run : box27686_31_gram688_right.bind (run row27686Orientation.signs 44 0x926596a392a35273a653a94395436352964275a164a1a471a37163715371437192a042a032a06450a940632042a764a5a67571a390a350a3a983a2735273a173a07360a2605275a154a173a1a471a371a931a431a03132a0) = box27686_31_gram692_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x926596a392a35273a653a94395436352964275a164a1a471a37163715371437192a042a032a06450a940632042a764a5a67571a390a350a3a983a2735273a173a07360a2605275a154a173a1a471a371a931a431a03132a0 box27686_31_gram692_run0_eq (box27686_31_gram692_run32_eq)

def box27686_31_gram692 : Tree 12 := .close 44 0x926596a392a35273a653a94395436352964275a164a1a471a37163715371437192a042a032a06450a940632042a764a5a67571a390a350a3a983a2735273a173a07360a2605275a154a173a1a471a371a931a431a03132a0
private theorem box27686_31_gram692_checked : box27686_31_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram688_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram692_run (by decide +kernel)

def box27686_31_gram688 : Tree 12 := .split 13 0xa273527332a0a27332a0a27332a09840a273a073a37170313270 1 10 (149206815387192) box27686_31_gram689 box27686_31_gram692
private theorem box27686_31_gram688_checked : box27686_31_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram686_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram688_run box27686_31_gram688_left_eq box27686_31_gram688_right_eq box27686_31_gram689_checked box27686_31_gram692_checked

def box27686_31_gram686 : Tree 12 := .split 23 0x8493984080a3928382738073847153718431a031703150314031327087a3914387a175a1a3715371437173417031 3 7 (-35596339593504) box27686_31_gram687 box27686_31_gram688
private theorem box27686_31_gram686_checked : box27686_31_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram672_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram686_run box27686_31_gram686_left_eq box27686_31_gram686_right_eq box27686_31_gram687_checked box27686_31_gram688_checked

def box27686_31_gram672 : Tree 12 := .split 1 0xa931 1 7 (-102241985475212) box27686_31_gram673 box27686_31_gram686
theorem box27686_31_gram672_checked : box27686_31_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram636_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram672_run box27686_31_gram672_left_eq box27686_31_gram672_right_eq box27686_31_gram673_checked box27686_31_gram686_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
