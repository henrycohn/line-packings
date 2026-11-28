module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14.Bounds

/-! # Gram checks for row 27924 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram0_left.bind (run row27924Orientation.signs 10 0x9283321021303210502121303210213082713271))).map Grid.toRows)
private def box27924_14_gram1_run0 : Option (Grid 12) := box27924_14_gram1_run0Rows.map Grid.ofRows
private theorem box27924_14_gram1_run0_eq : (box27924_14_gram0_left.bind (run row27924Orientation.signs 10 0x9283321021303210502121303210213082713271)) = box27924_14_gram1_run0 := by decide +kernel

private theorem box27924_14_gram1_run : box27924_14_gram0_left.bind (run row27924Orientation.signs 10 0x9283321021303210502121303210213082713271) = box27924_14_gram1_run0 :=
  box27924_14_gram1_run0_eq

private def box27924_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram1_run0 0 0 3 7 (69723620720748) false).map Grid.toRows)
private def box27924_14_gram1_left : Option (Grid 12) := box27924_14_gram1_leftRows.map Grid.ofRows
private theorem box27924_14_gram1_left_eq : splitChild? row27924Orientation.signs box27924_14_gram1_run0 0 0 3 7 (69723620720748) false = box27924_14_gram1_left := by decide +kernel

private def box27924_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram1_run0 0 0 3 7 (69723620720748) true).map Grid.toRows)
private def box27924_14_gram1_right : Option (Grid 12) := box27924_14_gram1_rightRows.map Grid.ofRows
private theorem box27924_14_gram1_right_eq : splitChild? row27924Orientation.signs box27924_14_gram1_run0 0 0 3 7 (69723620720748) true = box27924_14_gram1_right := by decide +kernel

private theorem box27924_14_gram2_run : box27924_14_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_14_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_14_gram1_left

private def box27924_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram1_left 0 0 1 7 (-144494354720726) false).map Grid.toRows)
private def box27924_14_gram2_left : Option (Grid 12) := box27924_14_gram2_leftRows.map Grid.ofRows
private theorem box27924_14_gram2_left_eq : splitChild? row27924Orientation.signs box27924_14_gram1_left 0 0 1 7 (-144494354720726) false = box27924_14_gram2_left := by decide +kernel

private def box27924_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram1_left 0 0 1 7 (-144494354720726) true).map Grid.toRows)
private def box27924_14_gram2_right : Option (Grid 12) := box27924_14_gram2_rightRows.map Grid.ofRows
private theorem box27924_14_gram2_right_eq : splitChild? row27924Orientation.signs box27924_14_gram1_left 0 0 1 7 (-144494354720726) true = box27924_14_gram2_right := by decide +kernel

private def box27924_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram2_left.bind (run row27924Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27924_14_gram3_run0 : Option (Grid 12) := box27924_14_gram3_run0Rows.map Grid.ofRows
private theorem box27924_14_gram3_run0_eq : (box27924_14_gram2_left.bind (run row27924Orientation.signs 1 0x3271)) = box27924_14_gram3_run0 := by decide +kernel

private theorem box27924_14_gram3_run : box27924_14_gram2_left.bind (run row27924Orientation.signs 1 0x3271) = box27924_14_gram3_run0 :=
  box27924_14_gram3_run0_eq

def box27924_14_gram3 : Tree 12 := .close 1 0x3271
private theorem box27924_14_gram3_checked : box27924_14_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram3_run (by decide +kernel)

private def box27924_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram2_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_14_gram4_run0 : Option (Grid 12) := box27924_14_gram4_run0Rows.map Grid.ofRows
private theorem box27924_14_gram4_run0_eq : (box27924_14_gram2_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_14_gram4_run0 := by decide +kernel

private theorem box27924_14_gram4_run : box27924_14_gram2_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_14_gram4_run0 :=
  box27924_14_gram4_run0_eq

private def box27924_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram4_run0 0 0 3 7 (49250991489729) false).map Grid.toRows)
private def box27924_14_gram4_left : Option (Grid 12) := box27924_14_gram4_leftRows.map Grid.ofRows
private theorem box27924_14_gram4_left_eq : splitChild? row27924Orientation.signs box27924_14_gram4_run0 0 0 3 7 (49250991489729) false = box27924_14_gram4_left := by decide +kernel

private def box27924_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram4_run0 0 0 3 7 (49250991489729) true).map Grid.toRows)
private def box27924_14_gram4_right : Option (Grid 12) := box27924_14_gram4_rightRows.map Grid.ofRows
private theorem box27924_14_gram4_right_eq : splitChild? row27924Orientation.signs box27924_14_gram4_run0 0 0 3 7 (49250991489729) true = box27924_14_gram4_right := by decide +kernel

private def box27924_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram4_left.bind (run row27924Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27924_14_gram5_run0 : Option (Grid 12) := box27924_14_gram5_run0Rows.map Grid.ofRows
private theorem box27924_14_gram5_run0_eq : (box27924_14_gram4_left.bind (run row27924Orientation.signs 1 0x4350)) = box27924_14_gram5_run0 := by decide +kernel

private theorem box27924_14_gram5_run : box27924_14_gram4_left.bind (run row27924Orientation.signs 1 0x4350) = box27924_14_gram5_run0 :=
  box27924_14_gram5_run0_eq

private def box27924_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram5_run0 0 0 1 7 (-128602331670674) false).map Grid.toRows)
private def box27924_14_gram5_left : Option (Grid 12) := box27924_14_gram5_leftRows.map Grid.ofRows
private theorem box27924_14_gram5_left_eq : splitChild? row27924Orientation.signs box27924_14_gram5_run0 0 0 1 7 (-128602331670674) false = box27924_14_gram5_left := by decide +kernel

private def box27924_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram5_run0 0 0 1 7 (-128602331670674) true).map Grid.toRows)
private def box27924_14_gram5_right : Option (Grid 12) := box27924_14_gram5_rightRows.map Grid.ofRows
private theorem box27924_14_gram5_right_eq : splitChild? row27924Orientation.signs box27924_14_gram5_run0 0 0 1 7 (-128602331670674) true = box27924_14_gram5_right := by decide +kernel

private def box27924_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram5_left.bind (run row27924Orientation.signs 32 0x21a991a6a265a174617465b3a793a352635261527642a542913292a1a28142319621762153214310321064a861a8a586a18663a5a365a26586a4a58465b3978392835273a562645263526152a28140514031862185217321532150212130321061a8a18686a465b364526352615242318621532121304310321065b363526152913265b3527386726352732153212130321065b3928352736532532121306320321052736352605242514051a5418541504140315321502143502130321052732173507354714371827132717031))).map Grid.toRows)
private def box27924_14_gram6_run0 : Option (Grid 12) := box27924_14_gram6_run0Rows.map Grid.ofRows
private theorem box27924_14_gram6_run0_eq : (box27924_14_gram5_left.bind (run row27924Orientation.signs 32 0x21a991a6a265a174617465b3a793a352635261527642a542913292a1a28142319621762153214310321064a861a8a586a18663a5a365a26586a4a58465b3978392835273a562645263526152a28140514031862185217321532150212130321061a8a18686a465b364526352615242318621532121304310321065b363526152913265b3527386726352732153212130321065b3928352736532532121306320321052736352605242514051a5418541504140315321502143502130321052732173507354714371827132717031)) = box27924_14_gram6_run0 := by decide +kernel

private def box27924_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram6_run0.bind (run row27924Orientation.signs 32 0x21a991a6a265a174617465b3a793a352635261527642a542913292a1a28142319621762153214310321064a861a8a586a18663a5a365a26586a4a58465b3978392835273a562645263526152a28140514031862185217321532150212130321061a8a18686a465b364526352615242318621532121304310321065b363526152913265b352738672635273215321))).map Grid.toRows)
private def box27924_14_gram6_run32 : Option (Grid 12) := box27924_14_gram6_run32Rows.map Grid.ofRows
private theorem box27924_14_gram6_run32_eq : (box27924_14_gram6_run0.bind (run row27924Orientation.signs 32 0x21a991a6a265a174617465b3a793a352635261527642a542913292a1a28142319621762153214310321064a861a8a586a18663a5a365a26586a4a58465b3978392835273a562645263526152a28140514031862185217321532150212130321061a8a18686a465b364526352615242318621532121304310321065b363526152913265b352738672635273215321)) = box27924_14_gram6_run32 := by decide +kernel

private def box27924_14_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram6_run32.bind (run row27924Orientation.signs 32 0x21a991a6a265a174617465b3a793a352635261527642a542913292a1a28142319621762153214310321064a861a8a586a18663a5a365a26586a4a58465b3978392835273a562645263526152a281))).map Grid.toRows)
private def box27924_14_gram6_run64 : Option (Grid 12) := box27924_14_gram6_run64Rows.map Grid.ofRows
private theorem box27924_14_gram6_run64_eq : (box27924_14_gram6_run32.bind (run row27924Orientation.signs 32 0x21a991a6a265a174617465b3a793a352635261527642a542913292a1a28142319621762153214310321064a861a8a586a18663a5a365a26586a4a58465b3978392835273a562645263526152a281)) = box27924_14_gram6_run64 := by decide +kernel

private def box27924_14_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram6_run64.bind (run row27924Orientation.signs 7 0x21a991a6a265a174617465b3a793))).map Grid.toRows)
private def box27924_14_gram6_run96 : Option (Grid 12) := box27924_14_gram6_run96Rows.map Grid.ofRows
private theorem box27924_14_gram6_run96_eq : (box27924_14_gram6_run64.bind (run row27924Orientation.signs 7 0x21a991a6a265a174617465b3a793)) = box27924_14_gram6_run96 := by decide +kernel

private theorem box27924_14_gram6_run : box27924_14_gram5_left.bind (run row27924Orientation.signs 103 0x21a991a6a265a174617465b3a793a352635261527642a542913292a1a28142319621762153214310321064a861a8a586a18663a5a365a26586a4a58465b3978392835273a562645263526152a28140514031862185217321532150212130321061a8a18686a465b364526352615242318621532121304310321065b363526152913265b3527386726352732153212130321065b3928352736532532121306320321052736352605242514051a5418541504140315321502143502130321052732173507354714371827132717031) = box27924_14_gram6_run96 :=
  run_from_eq row27924Orientation.signs 32 71 0x21a991a6a265a174617465b3a793a352635261527642a542913292a1a28142319621762153214310321064a861a8a586a18663a5a365a26586a4a58465b3978392835273a562645263526152a28140514031862185217321532150212130321061a8a18686a465b364526352615242318621532121304310321065b363526152913265b3527386726352732153212130321065b3928352736532532121306320321052736352605242514051a5418541504140315321502143502130321052732173507354714371827132717031 box27924_14_gram6_run0_eq (run_from_eq row27924Orientation.signs 32 39 0x21a991a6a265a174617465b3a793a352635261527642a542913292a1a28142319621762153214310321064a861a8a586a18663a5a365a26586a4a58465b3978392835273a562645263526152a28140514031862185217321532150212130321061a8a18686a465b364526352615242318621532121304310321065b363526152913265b352738672635273215321 box27924_14_gram6_run32_eq (run_from_eq row27924Orientation.signs 32 7 0x21a991a6a265a174617465b3a793a352635261527642a542913292a1a28142319621762153214310321064a861a8a586a18663a5a365a26586a4a58465b3978392835273a562645263526152a281 box27924_14_gram6_run64_eq (box27924_14_gram6_run96_eq)))

def box27924_14_gram6 : Tree 12 := .close 103 0x21a991a6a265a174617465b3a793a352635261527642a542913292a1a28142319621762153214310321064a861a8a586a18663a5a365a26586a4a58465b3978392835273a562645263526152a28140514031862185217321532150212130321061a8a18686a465b364526352615242318621532121304310321065b363526152913265b3527386726352732153212130321065b3928352736532532121306320321052736352605242514051a5418541504140315321502143502130321052732173507354714371827132717031
private theorem box27924_14_gram6_checked : box27924_14_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram6_run (by decide +kernel)

private def box27924_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram5_right.bind (run row27924Orientation.signs 10 0x9153605252735073a5415341a384547143717031))).map Grid.toRows)
private def box27924_14_gram7_run0 : Option (Grid 12) := box27924_14_gram7_run0Rows.map Grid.ofRows
private theorem box27924_14_gram7_run0_eq : (box27924_14_gram5_right.bind (run row27924Orientation.signs 10 0x9153605252735073a5415341a384547143717031)) = box27924_14_gram7_run0 := by decide +kernel

private theorem box27924_14_gram7_run : box27924_14_gram5_right.bind (run row27924Orientation.signs 10 0x9153605252735073a5415341a384547143717031) = box27924_14_gram7_run0 :=
  box27924_14_gram7_run0_eq

private def box27924_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram7_run0 0 0 3 7 (39014676874219) false).map Grid.toRows)
private def box27924_14_gram7_left : Option (Grid 12) := box27924_14_gram7_leftRows.map Grid.ofRows
private theorem box27924_14_gram7_left_eq : splitChild? row27924Orientation.signs box27924_14_gram7_run0 0 0 3 7 (39014676874219) false = box27924_14_gram7_left := by decide +kernel

private def box27924_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram7_run0 0 0 3 7 (39014676874219) true).map Grid.toRows)
private def box27924_14_gram7_right : Option (Grid 12) := box27924_14_gram7_rightRows.map Grid.ofRows
private theorem box27924_14_gram7_right_eq : splitChild? row27924Orientation.signs box27924_14_gram7_run0 0 0 3 7 (39014676874219) true = box27924_14_gram7_right := by decide +kernel

private def box27924_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram7_left.bind (run row27924Orientation.signs 32 0xa36565b36352b475b17565b3635265b3635265b3635265b3b873b7536352b39765b3b75365b26320b397a5848573b2735273b753b253635260525341b39797835073b75343717031))).map Grid.toRows)
private def box27924_14_gram8_run0 : Option (Grid 12) := box27924_14_gram8_run0Rows.map Grid.ofRows
private theorem box27924_14_gram8_run0_eq : (box27924_14_gram7_left.bind (run row27924Orientation.signs 32 0xa36565b36352b475b17565b3635265b3635265b3635265b3b873b7536352b39765b3b75365b26320b397a5848573b2735273b753b253635260525341b39797835073b75343717031)) = box27924_14_gram8_run0 := by decide +kernel

private def box27924_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram8_run0.bind (run row27924Orientation.signs 4 0xa36565b36352b475))).map Grid.toRows)
private def box27924_14_gram8_run32 : Option (Grid 12) := box27924_14_gram8_run32Rows.map Grid.ofRows
private theorem box27924_14_gram8_run32_eq : (box27924_14_gram8_run0.bind (run row27924Orientation.signs 4 0xa36565b36352b475)) = box27924_14_gram8_run32 := by decide +kernel

private theorem box27924_14_gram8_run : box27924_14_gram7_left.bind (run row27924Orientation.signs 36 0xa36565b36352b475b17565b3635265b3635265b3635265b3b873b7536352b39765b3b75365b26320b397a5848573b2735273b753b253635260525341b39797835073b75343717031) = box27924_14_gram8_run32 :=
  run_from_eq row27924Orientation.signs 32 4 0xa36565b36352b475b17565b3635265b3635265b3635265b3b873b7536352b39765b3b75365b26320b397a5848573b2735273b753b253635260525341b39797835073b75343717031 box27924_14_gram8_run0_eq (box27924_14_gram8_run32_eq)

private def box27924_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram8_run32 0 0 1 7 (-120656320145648) false).map Grid.toRows)
private def box27924_14_gram8_left : Option (Grid 12) := box27924_14_gram8_leftRows.map Grid.ofRows
private theorem box27924_14_gram8_left_eq : splitChild? row27924Orientation.signs box27924_14_gram8_run32 0 0 1 7 (-120656320145648) false = box27924_14_gram8_left := by decide +kernel

private def box27924_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_14_gram8_run32 0 0 1 7 (-120656320145648) true).map Grid.toRows)
private def box27924_14_gram8_right : Option (Grid 12) := box27924_14_gram8_rightRows.map Grid.ofRows
private theorem box27924_14_gram8_right_eq : splitChild? row27924Orientation.signs box27924_14_gram8_run32 0 0 1 7 (-120656320145648) true = box27924_14_gram8_right := by decide +kernel

private def box27924_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram8_left.bind (run row27924Orientation.signs 32 0x21a881a6a18682a5a265a17465b3a7935273a35263526152a54186212130321061a8b397a586a18686a563a5a365a265a17465b35273b7538672a56263526152a281534121303210a7b9a2b6ba84a58476b365b3527321737653b453ba436352b4715471437182713271))).map Grid.toRows)
private def box27924_14_gram9_run0 : Option (Grid 12) := box27924_14_gram9_run0Rows.map Grid.ofRows
private theorem box27924_14_gram9_run0_eq : (box27924_14_gram8_left.bind (run row27924Orientation.signs 32 0x21a881a6a18682a5a265a17465b3a7935273a35263526152a54186212130321061a8b397a586a18686a563a5a365a265a17465b35273b7538672a56263526152a281534121303210a7b9a2b6ba84a58476b365b3527321737653b453ba436352b4715471437182713271)) = box27924_14_gram9_run0 := by decide +kernel

private def box27924_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram9_run0.bind (run row27924Orientation.signs 21 0x21a881a6a18682a5a265a17465b3a7935273a35263526152a54186212130321061a8b397a586a18686a5))).map Grid.toRows)
private def box27924_14_gram9_run32 : Option (Grid 12) := box27924_14_gram9_run32Rows.map Grid.ofRows
private theorem box27924_14_gram9_run32_eq : (box27924_14_gram9_run0.bind (run row27924Orientation.signs 21 0x21a881a6a18682a5a265a17465b3a7935273a35263526152a54186212130321061a8b397a586a18686a5)) = box27924_14_gram9_run32 := by decide +kernel

private theorem box27924_14_gram9_run : box27924_14_gram8_left.bind (run row27924Orientation.signs 53 0x21a881a6a18682a5a265a17465b3a7935273a35263526152a54186212130321061a8b397a586a18686a563a5a365a265a17465b35273b7538672a56263526152a281534121303210a7b9a2b6ba84a58476b365b3527321737653b453ba436352b4715471437182713271) = box27924_14_gram9_run32 :=
  run_from_eq row27924Orientation.signs 32 21 0x21a881a6a18682a5a265a17465b3a7935273a35263526152a54186212130321061a8b397a586a18686a563a5a365a265a17465b35273b7538672a56263526152a281534121303210a7b9a2b6ba84a58476b365b3527321737653b453ba436352b4715471437182713271 box27924_14_gram9_run0_eq (box27924_14_gram9_run32_eq)

def box27924_14_gram9 : Tree 12 := .close 53 0x21a881a6a18682a5a265a17465b3a7935273a35263526152a54186212130321061a8b397a586a18686a563a5a365a265a17465b35273b7538672a56263526152a281534121303210a7b9a2b6ba84a58476b365b3527321737653b453ba436352b4715471437182713271
private theorem box27924_14_gram9_checked : box27924_14_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27924_14_gram9_run (by decide +kernel)

private def box27924_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram8_right.bind (run row27924Orientation.signs 32 0x21a9a265a17465b3a793a352635292a1a5412190a2b663a5ba84a584a17465b3b873b273b753a592a192a352635292a12130a7b9a5b9b397a2b6b475ba84a17465b3b8739573b27392735273b753b453b45153413270a7b9b175ba849083847391738073b453ba43547143717031))).map Grid.toRows)
private def box27924_14_gram10_run0 : Option (Grid 12) := box27924_14_gram10_run0Rows.map Grid.ofRows
private theorem box27924_14_gram10_run0_eq : (box27924_14_gram8_right.bind (run row27924Orientation.signs 32 0x21a9a265a17465b3a793a352635292a1a5412190a2b663a5ba84a584a17465b3b873b273b753a592a192a352635292a12130a7b9a5b9b397a2b6b475ba84a17465b3b8739573b27392735273b753b453b45153413270a7b9b175ba849083847391738073b453ba43547143717031)) = box27924_14_gram10_run0 := by decide +kernel

private def box27924_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram10_run0.bind (run row27924Orientation.signs 23 0x21a9a265a17465b3a793a352635292a1a5412190a2b663a5ba84a584a17465b3b873b273b753a592a192a3526352))).map Grid.toRows)
private def box27924_14_gram10_run32 : Option (Grid 12) := box27924_14_gram10_run32Rows.map Grid.ofRows
private theorem box27924_14_gram10_run32_eq : (box27924_14_gram10_run0.bind (run row27924Orientation.signs 23 0x21a9a265a17465b3a793a352635292a1a5412190a2b663a5ba84a584a17465b3b873b273b753a592a192a3526352)) = box27924_14_gram10_run32 := by decide +kernel

private theorem box27924_14_gram10_run : box27924_14_gram8_right.bind (run row27924Orientation.signs 55 0x21a9a265a17465b3a793a352635292a1a5412190a2b663a5ba84a584a17465b3b873b273b753a592a192a352635292a12130a7b9a5b9b397a2b6b475ba84a17465b3b8739573b27392735273b753b453b45153413270a7b9b175ba849083847391738073b453ba43547143717031) = box27924_14_gram10_run32 :=
  run_from_eq row27924Orientation.signs 32 23 0x21a9a265a17465b3a793a352635292a1a5412190a2b663a5ba84a584a17465b3b873b273b753a592a192a352635292a12130a7b9a5b9b397a2b6b475ba84a17465b3b8739573b27392735273b753b453b45153413270a7b9b175ba849083847391738073b453ba43547143717031 box27924_14_gram10_run0_eq (box27924_14_gram10_run32_eq)

def box27924_14_gram10 : Tree 12 := .close 55 0x21a9a265a17465b3a793a352635292a1a5412190a2b663a5ba84a584a17465b3b873b273b753a592a192a352635292a12130a7b9a5b9b397a2b6b475ba84a17465b3b8739573b27392735273b753b453b45153413270a7b9b175ba849083847391738073b453ba43547143717031
private theorem box27924_14_gram10_checked : box27924_14_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram10_run (by decide +kernel)

def box27924_14_gram8 : Tree 12 := .split 36 0xa36565b36352b475b17565b3635265b3635265b3635265b3b873b7536352b39765b3b75365b26320b397a5848573b2735273b753b253635260525341b39797835073b75343717031 1 7 (-120656320145648) box27924_14_gram9 box27924_14_gram10
private theorem box27924_14_gram8_checked : box27924_14_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram8_run box27924_14_gram8_left_eq box27924_14_gram8_right_eq box27924_14_gram9_checked box27924_14_gram10_checked

private def box27924_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram7_right.bind (run row27924Orientation.signs 32 0xa074a054a793a562a062a352a0526052a291a741a54121303210528792b6a186b265a265a18465b3b27392738273b753a5629652865263526152a542a2914251862150212130321086b9b3975287a2b6817565b3b8738573b27392738273b753ba439652635261522130962032108597b397b47565b39573927391739073b75365b260524031213063203210b897b3979783b273527321735073b7536352437132717031))).map Grid.toRows)
private def box27924_14_gram11_run0 : Option (Grid 12) := box27924_14_gram11_run0Rows.map Grid.ofRows
private theorem box27924_14_gram11_run0_eq : (box27924_14_gram7_right.bind (run row27924Orientation.signs 32 0xa074a054a793a562a062a352a0526052a291a741a54121303210528792b6a186b265a265a18465b3b27392738273b753a5629652865263526152a542a2914251862150212130321086b9b3975287a2b6817565b3b8738573b27392738273b753ba439652635261522130962032108597b397b47565b39573927391739073b75365b260524031213063203210b897b3979783b273527321735073b7536352437132717031)) = box27924_14_gram11_run0 := by decide +kernel

private def box27924_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram11_run0.bind (run row27924Orientation.signs 32 0xa074a054a793a562a062a352a0526052a291a741a54121303210528792b6a186b265a265a18465b3b27392738273b753a5629652865263526152a542a2914251862150212130321086b9b3975287a2b6817565b3b8738573b27392738273b753ba439652))).map Grid.toRows)
private def box27924_14_gram11_run32 : Option (Grid 12) := box27924_14_gram11_run32Rows.map Grid.ofRows
private theorem box27924_14_gram11_run32_eq : (box27924_14_gram11_run0.bind (run row27924Orientation.signs 32 0xa074a054a793a562a062a352a0526052a291a741a54121303210528792b6a186b265a265a18465b3b27392738273b753a5629652865263526152a542a2914251862150212130321086b9b3975287a2b6817565b3b8738573b27392738273b753ba439652)) = box27924_14_gram11_run32 := by decide +kernel

private def box27924_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram11_run32.bind (run row27924Orientation.signs 18 0xa074a054a793a562a062a352a0526052a291a741a54121303210528792b6a186b265a265))).map Grid.toRows)
private def box27924_14_gram11_run64 : Option (Grid 12) := box27924_14_gram11_run64Rows.map Grid.ofRows
private theorem box27924_14_gram11_run64_eq : (box27924_14_gram11_run32.bind (run row27924Orientation.signs 18 0xa074a054a793a562a062a352a0526052a291a741a54121303210528792b6a186b265a265)) = box27924_14_gram11_run64 := by decide +kernel

private theorem box27924_14_gram11_run : box27924_14_gram7_right.bind (run row27924Orientation.signs 82 0xa074a054a793a562a062a352a0526052a291a741a54121303210528792b6a186b265a265a18465b3b27392738273b753a5629652865263526152a542a2914251862150212130321086b9b3975287a2b6817565b3b8738573b27392738273b753ba439652635261522130962032108597b397b47565b39573927391739073b75365b260524031213063203210b897b3979783b273527321735073b7536352437132717031) = box27924_14_gram11_run64 :=
  run_from_eq row27924Orientation.signs 32 50 0xa074a054a793a562a062a352a0526052a291a741a54121303210528792b6a186b265a265a18465b3b27392738273b753a5629652865263526152a542a2914251862150212130321086b9b3975287a2b6817565b3b8738573b27392738273b753ba439652635261522130962032108597b397b47565b39573927391739073b75365b260524031213063203210b897b3979783b273527321735073b7536352437132717031 box27924_14_gram11_run0_eq (run_from_eq row27924Orientation.signs 32 18 0xa074a054a793a562a062a352a0526052a291a741a54121303210528792b6a186b265a265a18465b3b27392738273b753a5629652865263526152a542a2914251862150212130321086b9b3975287a2b6817565b3b8738573b27392738273b753ba439652 box27924_14_gram11_run32_eq (box27924_14_gram11_run64_eq))

def box27924_14_gram11 : Tree 12 := .close 82 0xa074a054a793a562a062a352a0526052a291a741a54121303210528792b6a186b265a265a18465b3b27392738273b753a5629652865263526152a542a2914251862150212130321086b9b3975287a2b6817565b3b8738573b27392738273b753ba439652635261522130962032108597b397b47565b39573927391739073b75365b260524031213063203210b897b3979783b273527321735073b7536352437132717031
private theorem box27924_14_gram11_checked : box27924_14_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram11_run (by decide +kernel)

def box27924_14_gram7 : Tree 12 := .split 10 0x9153605252735073a5415341a384547143717031 3 7 (39014676874219) box27924_14_gram8 box27924_14_gram11
private theorem box27924_14_gram7_checked : box27924_14_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram7_run box27924_14_gram7_left_eq box27924_14_gram7_right_eq box27924_14_gram8_checked box27924_14_gram11_checked

def box27924_14_gram5 : Tree 12 := .split 1 0x4350 1 7 (-128602331670674) box27924_14_gram6 box27924_14_gram7
private theorem box27924_14_gram5_checked : box27924_14_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram5_run box27924_14_gram5_left_eq box27924_14_gram5_right_eq box27924_14_gram6_checked box27924_14_gram7_checked

private def box27924_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram4_right.bind (run row27924Orientation.signs 32 0x21a6a265a174a5626152a281a541a7902130321061a85287a08465b385739073a162a06263526152605270325032a281703140318621532150214350213032105287a18465b3857380738172635261527132547143715321528765b3857382738521532121306320321052738672817263526052653271325321a0212130632032108273527350736052a2815321502121303210827352735321213032109783217332717031))).map Grid.toRows)
private def box27924_14_gram12_run0 : Option (Grid 12) := box27924_14_gram12_run0Rows.map Grid.ofRows
private theorem box27924_14_gram12_run0_eq : (box27924_14_gram4_right.bind (run row27924Orientation.signs 32 0x21a6a265a174a5626152a281a541a7902130321061a85287a08465b385739073a162a06263526152605270325032a281703140318621532150214350213032105287a18465b3857380738172635261527132547143715321528765b3857382738521532121306320321052738672817263526052653271325321a0212130632032108273527350736052a2815321502121303210827352735321213032109783217332717031)) = box27924_14_gram12_run0 := by decide +kernel

private def box27924_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram12_run0.bind (run row27924Orientation.signs 32 0x21a6a265a174a5626152a281a541a7902130321061a85287a08465b385739073a162a06263526152605270325032a281703140318621532150214350213032105287a18465b3857380738172635261527132547143715321528765b385738273852153212130))).map Grid.toRows)
private def box27924_14_gram12_run32 : Option (Grid 12) := box27924_14_gram12_run32Rows.map Grid.ofRows
private theorem box27924_14_gram12_run32_eq : (box27924_14_gram12_run0.bind (run row27924Orientation.signs 32 0x21a6a265a174a5626152a281a541a7902130321061a85287a08465b385739073a162a06263526152605270325032a281703140318621532150214350213032105287a18465b3857380738172635261527132547143715321528765b385738273852153212130)) = box27924_14_gram12_run32 := by decide +kernel

private def box27924_14_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram12_run32.bind (run row27924Orientation.signs 19 0x21a6a265a174a5626152a281a541a7902130321061a85287a08465b385739073a162a0626352))).map Grid.toRows)
private def box27924_14_gram12_run64 : Option (Grid 12) := box27924_14_gram12_run64Rows.map Grid.ofRows
private theorem box27924_14_gram12_run64_eq : (box27924_14_gram12_run32.bind (run row27924Orientation.signs 19 0x21a6a265a174a5626152a281a541a7902130321061a85287a08465b385739073a162a0626352)) = box27924_14_gram12_run64 := by decide +kernel

private theorem box27924_14_gram12_run : box27924_14_gram4_right.bind (run row27924Orientation.signs 83 0x21a6a265a174a5626152a281a541a7902130321061a85287a08465b385739073a162a06263526152605270325032a281703140318621532150214350213032105287a18465b3857380738172635261527132547143715321528765b3857382738521532121306320321052738672817263526052653271325321a0212130632032108273527350736052a2815321502121303210827352735321213032109783217332717031) = box27924_14_gram12_run64 :=
  run_from_eq row27924Orientation.signs 32 51 0x21a6a265a174a5626152a281a541a7902130321061a85287a08465b385739073a162a06263526152605270325032a281703140318621532150214350213032105287a18465b3857380738172635261527132547143715321528765b3857382738521532121306320321052738672817263526052653271325321a0212130632032108273527350736052a2815321502121303210827352735321213032109783217332717031 box27924_14_gram12_run0_eq (run_from_eq row27924Orientation.signs 32 19 0x21a6a265a174a5626152a281a541a7902130321061a85287a08465b385739073a162a06263526152605270325032a281703140318621532150214350213032105287a18465b3857380738172635261527132547143715321528765b385738273852153212130 box27924_14_gram12_run32_eq (box27924_14_gram12_run64_eq))

def box27924_14_gram12 : Tree 12 := .close 83 0x21a6a265a174a5626152a281a541a7902130321061a85287a08465b385739073a162a06263526152605270325032a281703140318621532150214350213032105287a18465b3857380738172635261527132547143715321528765b3857382738521532121306320321052738672817263526052653271325321a0212130632032108273527350736052a2815321502121303210827352735321213032109783217332717031
private theorem box27924_14_gram12_checked : box27924_14_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram12_run (by decide +kernel)

def box27924_14_gram4 : Tree 12 := .split 1 0x5471 3 7 (49250991489729) box27924_14_gram5 box27924_14_gram12
private theorem box27924_14_gram4_checked : box27924_14_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_14_gram4_run box27924_14_gram4_left_eq box27924_14_gram4_right_eq box27924_14_gram5_checked box27924_14_gram12_checked

def box27924_14_gram2 : Tree 12 := .split 0 0x0 1 7 (-144494354720726) box27924_14_gram3 box27924_14_gram4
private theorem box27924_14_gram2_checked : box27924_14_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram2_run box27924_14_gram2_left_eq box27924_14_gram2_right_eq box27924_14_gram3_checked box27924_14_gram4_checked

private def box27924_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_14_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27924_14_gram13_run0 : Option (Grid 12) := box27924_14_gram13_run0Rows.map Grid.ofRows
private theorem box27924_14_gram13_run0_eq : (box27924_14_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271)) = box27924_14_gram13_run0 := by decide +kernel

private theorem box27924_14_gram13_run : box27924_14_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271) = box27924_14_gram13_run0 :=
  box27924_14_gram13_run0_eq

def box27924_14_gram13 : Tree 12 := .close 3 0x321021733271
private theorem box27924_14_gram13_checked : box27924_14_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_14_gram13_run (by decide +kernel)

def box27924_14_gram1 : Tree 12 := .split 10 0x9283321021303210502121303210213082713271 3 7 (69723620720748) box27924_14_gram2 box27924_14_gram13
theorem box27924_14_gram1_checked : box27924_14_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_14_gram1_run box27924_14_gram1_left_eq box27924_14_gram1_right_eq box27924_14_gram2_checked box27924_14_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
