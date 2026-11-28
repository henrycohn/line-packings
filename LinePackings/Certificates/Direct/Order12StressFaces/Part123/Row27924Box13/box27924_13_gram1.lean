module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box13.Bounds

/-! # Gram checks for row 27924 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram0_left.bind (run row27924Orientation.signs 10 0x5021321021303210923021303210213082713271))).map Grid.toRows)
private def box27924_13_gram1_run0 : Option (Grid 12) := box27924_13_gram1_run0Rows.map Grid.ofRows
private theorem box27924_13_gram1_run0_eq : (box27924_13_gram0_left.bind (run row27924Orientation.signs 10 0x5021321021303210923021303210213082713271)) = box27924_13_gram1_run0 := by decide +kernel

private theorem box27924_13_gram1_run : box27924_13_gram0_left.bind (run row27924Orientation.signs 10 0x5021321021303210923021303210213082713271) = box27924_13_gram1_run0 :=
  box27924_13_gram1_run0_eq

private def box27924_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram1_run0 0 0 3 7 (72174378101755) false).map Grid.toRows)
private def box27924_13_gram1_left : Option (Grid 12) := box27924_13_gram1_leftRows.map Grid.ofRows
private theorem box27924_13_gram1_left_eq : splitChild? row27924Orientation.signs box27924_13_gram1_run0 0 0 3 7 (72174378101755) false = box27924_13_gram1_left := by decide +kernel

private def box27924_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram1_run0 0 0 3 7 (72174378101755) true).map Grid.toRows)
private def box27924_13_gram1_right : Option (Grid 12) := box27924_13_gram1_rightRows.map Grid.ofRows
private theorem box27924_13_gram1_right_eq : splitChild? row27924Orientation.signs box27924_13_gram1_run0 0 0 3 7 (72174378101755) true = box27924_13_gram1_right := by decide +kernel

private theorem box27924_13_gram2_run : box27924_13_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_13_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_13_gram1_left

private def box27924_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram1_left 0 0 1 7 (-145895826309951) false).map Grid.toRows)
private def box27924_13_gram2_left : Option (Grid 12) := box27924_13_gram2_leftRows.map Grid.ofRows
private theorem box27924_13_gram2_left_eq : splitChild? row27924Orientation.signs box27924_13_gram1_left 0 0 1 7 (-145895826309951) false = box27924_13_gram2_left := by decide +kernel

private def box27924_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram1_left 0 0 1 7 (-145895826309951) true).map Grid.toRows)
private def box27924_13_gram2_right : Option (Grid 12) := box27924_13_gram2_rightRows.map Grid.ofRows
private theorem box27924_13_gram2_right_eq : splitChild? row27924Orientation.signs box27924_13_gram1_left 0 0 1 7 (-145895826309951) true = box27924_13_gram2_right := by decide +kernel

private def box27924_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram2_left.bind (run row27924Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27924_13_gram3_run0 : Option (Grid 12) := box27924_13_gram3_run0Rows.map Grid.ofRows
private theorem box27924_13_gram3_run0_eq : (box27924_13_gram2_left.bind (run row27924Orientation.signs 1 0x3271)) = box27924_13_gram3_run0 := by decide +kernel

private theorem box27924_13_gram3_run : box27924_13_gram2_left.bind (run row27924Orientation.signs 1 0x3271) = box27924_13_gram3_run0 :=
  box27924_13_gram3_run0_eq

def box27924_13_gram3 : Tree 12 := .close 1 0x3271
private theorem box27924_13_gram3_checked : box27924_13_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram3_run (by decide +kernel)

private def box27924_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram2_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_13_gram4_run0 : Option (Grid 12) := box27924_13_gram4_run0Rows.map Grid.ofRows
private theorem box27924_13_gram4_run0_eq : (box27924_13_gram2_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_13_gram4_run0 := by decide +kernel

private theorem box27924_13_gram4_run : box27924_13_gram2_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_13_gram4_run0 :=
  box27924_13_gram4_run0_eq

private def box27924_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram4_run0 0 0 3 7 (49928335102041) false).map Grid.toRows)
private def box27924_13_gram4_left : Option (Grid 12) := box27924_13_gram4_leftRows.map Grid.ofRows
private theorem box27924_13_gram4_left_eq : splitChild? row27924Orientation.signs box27924_13_gram4_run0 0 0 3 7 (49928335102041) false = box27924_13_gram4_left := by decide +kernel

private def box27924_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram4_run0 0 0 3 7 (49928335102041) true).map Grid.toRows)
private def box27924_13_gram4_right : Option (Grid 12) := box27924_13_gram4_rightRows.map Grid.ofRows
private theorem box27924_13_gram4_right_eq : splitChild? row27924Orientation.signs box27924_13_gram4_run0 0 0 3 7 (49928335102041) true = box27924_13_gram4_right := by decide +kernel

private def box27924_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram4_left.bind (run row27924Orientation.signs 2 0x43509783))).map Grid.toRows)
private def box27924_13_gram5_run0 : Option (Grid 12) := box27924_13_gram5_run0Rows.map Grid.ofRows
private theorem box27924_13_gram5_run0_eq : (box27924_13_gram4_left.bind (run row27924Orientation.signs 2 0x43509783)) = box27924_13_gram5_run0 := by decide +kernel

private theorem box27924_13_gram5_run : box27924_13_gram4_left.bind (run row27924Orientation.signs 2 0x43509783) = box27924_13_gram5_run0 :=
  box27924_13_gram5_run0_eq

private def box27924_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram5_run0 0 0 1 7 (-129363078335415) false).map Grid.toRows)
private def box27924_13_gram5_left : Option (Grid 12) := box27924_13_gram5_leftRows.map Grid.ofRows
private theorem box27924_13_gram5_left_eq : splitChild? row27924Orientation.signs box27924_13_gram5_run0 0 0 1 7 (-129363078335415) false = box27924_13_gram5_left := by decide +kernel

private def box27924_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram5_run0 0 0 1 7 (-129363078335415) true).map Grid.toRows)
private def box27924_13_gram5_right : Option (Grid 12) := box27924_13_gram5_rightRows.map Grid.ofRows
private theorem box27924_13_gram5_right_eq : splitChild? row27924Orientation.signs box27924_13_gram5_run0 0 0 1 7 (-129363078335415) true = box27924_13_gram5_right := by decide +kernel

private def box27924_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram5_left.bind (run row27924Orientation.signs 32 0x716476b36352615276426451652164a861a8a18686a563a565b35273b753a56263526152a281862153212130321061a8a18663a5a36586a4a58465b35273a562645263526152a28142318621852153212130431065b35273635261524051321065b352736352532150212130321065b3527365325321435021306320321052738672635260524251a541854150414031532143502130321052732173507354714371827132717031))).map Grid.toRows)
private def box27924_13_gram6_run0 : Option (Grid 12) := box27924_13_gram6_run0Rows.map Grid.ofRows
private theorem box27924_13_gram6_run0_eq : (box27924_13_gram5_left.bind (run row27924Orientation.signs 32 0x716476b36352615276426451652164a861a8a18686a563a565b35273b753a56263526152a281862153212130321061a8a18663a5a36586a4a58465b35273a562645263526152a28142318621852153212130431065b35273635261524051321065b352736352532150212130321065b3527365325321435021306320321052738672635260524251a541854150414031532143502130321052732173507354714371827132717031)) = box27924_13_gram6_run0 := by decide +kernel

private def box27924_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram6_run0.bind (run row27924Orientation.signs 32 0x716476b36352615276426451652164a861a8a18686a563a565b35273b753a56263526152a281862153212130321061a8a18663a5a36586a4a58465b35273a562645263526152a28142318621852153212130431065b35273635261524051321065b3527363525321))).map Grid.toRows)
private def box27924_13_gram6_run32 : Option (Grid 12) := box27924_13_gram6_run32Rows.map Grid.ofRows
private theorem box27924_13_gram6_run32_eq : (box27924_13_gram6_run0.bind (run row27924Orientation.signs 32 0x716476b36352615276426451652164a861a8a18686a563a565b35273b753a56263526152a281862153212130321061a8a18663a5a36586a4a58465b35273a562645263526152a28142318621852153212130431065b35273635261524051321065b3527363525321)) = box27924_13_gram6_run32 := by decide +kernel

private def box27924_13_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram6_run32.bind (run row27924Orientation.signs 20 0x716476b36352615276426451652164a861a8a18686a563a565b35273b753a56263526152a2818621))).map Grid.toRows)
private def box27924_13_gram6_run64 : Option (Grid 12) := box27924_13_gram6_run64Rows.map Grid.ofRows
private theorem box27924_13_gram6_run64_eq : (box27924_13_gram6_run32.bind (run row27924Orientation.signs 20 0x716476b36352615276426451652164a861a8a18686a563a565b35273b753a56263526152a2818621)) = box27924_13_gram6_run64 := by decide +kernel

private theorem box27924_13_gram6_run : box27924_13_gram5_left.bind (run row27924Orientation.signs 84 0x716476b36352615276426451652164a861a8a18686a563a565b35273b753a56263526152a281862153212130321061a8a18663a5a36586a4a58465b35273a562645263526152a28142318621852153212130431065b35273635261524051321065b352736352532150212130321065b3527365325321435021306320321052738672635260524251a541854150414031532143502130321052732173507354714371827132717031) = box27924_13_gram6_run64 :=
  run_from_eq row27924Orientation.signs 32 52 0x716476b36352615276426451652164a861a8a18686a563a565b35273b753a56263526152a281862153212130321061a8a18663a5a36586a4a58465b35273a562645263526152a28142318621852153212130431065b35273635261524051321065b352736352532150212130321065b3527365325321435021306320321052738672635260524251a541854150414031532143502130321052732173507354714371827132717031 box27924_13_gram6_run0_eq (run_from_eq row27924Orientation.signs 32 20 0x716476b36352615276426451652164a861a8a18686a563a565b35273b753a56263526152a281862153212130321061a8a18663a5a36586a4a58465b35273a562645263526152a28142318621852153212130431065b35273635261524051321065b3527363525321 box27924_13_gram6_run32_eq (box27924_13_gram6_run64_eq))

def box27924_13_gram6 : Tree 12 := .close 84 0x716476b36352615276426451652164a861a8a18686a563a565b35273b753a56263526152a281862153212130321061a8a18663a5a36586a4a58465b35273a562645263526152a28142318621852153212130431065b35273635261524051321065b352736352532150212130321065b3527365325321435021306320321052738672635260524251a541854150414031532143502130321052732173507354714371827132717031
private theorem box27924_13_gram6_checked : box27924_13_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram6_run (by decide +kernel)

private def box27924_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram5_right.bind (run row27924Orientation.signs 9 0x915360529573a54153415041403154714371))).map Grid.toRows)
private def box27924_13_gram7_run0 : Option (Grid 12) := box27924_13_gram7_run0Rows.map Grid.ofRows
private theorem box27924_13_gram7_run0_eq : (box27924_13_gram5_right.bind (run row27924Orientation.signs 9 0x915360529573a54153415041403154714371)) = box27924_13_gram7_run0 := by decide +kernel

private theorem box27924_13_gram7_run : box27924_13_gram5_right.bind (run row27924Orientation.signs 9 0x915360529573a54153415041403154714371) = box27924_13_gram7_run0 :=
  box27924_13_gram7_run0_eq

private def box27924_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram7_run0 0 0 3 7 (38805313602184) false).map Grid.toRows)
private def box27924_13_gram7_left : Option (Grid 12) := box27924_13_gram7_leftRows.map Grid.ofRows
private theorem box27924_13_gram7_left_eq : splitChild? row27924Orientation.signs box27924_13_gram7_run0 0 0 3 7 (38805313602184) false = box27924_13_gram7_left := by decide +kernel

private def box27924_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram7_run0 0 0 3 7 (38805313602184) true).map Grid.toRows)
private def box27924_13_gram7_right : Option (Grid 12) := box27924_13_gram7_rightRows.map Grid.ofRows
private theorem box27924_13_gram7_right_eq : splitChild? row27924Orientation.signs box27924_13_gram7_run0 0 0 3 7 (38805313602184) true = box27924_13_gram7_right := by decide +kernel

private def box27924_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram7_left.bind (run row27924Orientation.signs 23 0x65b3b873b397b475b75365b263526320b397b2735273b753b25360525341b397a384978352735073b75343717031))).map Grid.toRows)
private def box27924_13_gram8_run0 : Option (Grid 12) := box27924_13_gram8_run0Rows.map Grid.ofRows
private theorem box27924_13_gram8_run0_eq : (box27924_13_gram7_left.bind (run row27924Orientation.signs 23 0x65b3b873b397b475b75365b263526320b397b2735273b753b25360525341b397a384978352735073b75343717031)) = box27924_13_gram8_run0 := by decide +kernel

private theorem box27924_13_gram8_run : box27924_13_gram7_left.bind (run row27924Orientation.signs 23 0x65b3b873b397b475b75365b263526320b397b2735273b753b25360525341b397a384978352735073b75343717031) = box27924_13_gram8_run0 :=
  box27924_13_gram8_run0_eq

private def box27924_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram8_run0 0 0 1 7 (-121096704348147) false).map Grid.toRows)
private def box27924_13_gram8_left : Option (Grid 12) := box27924_13_gram8_leftRows.map Grid.ofRows
private theorem box27924_13_gram8_left_eq : splitChild? row27924Orientation.signs box27924_13_gram8_run0 0 0 1 7 (-121096704348147) false = box27924_13_gram8_left := by decide +kernel

private def box27924_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_13_gram8_run0 0 0 1 7 (-121096704348147) true).map Grid.toRows)
private def box27924_13_gram8_right : Option (Grid 12) := box27924_13_gram8_rightRows.map Grid.ofRows
private theorem box27924_13_gram8_right_eq : splitChild? row27924Orientation.signs box27924_13_gram8_run0 0 0 1 7 (-121096704348147) true = box27924_13_gram8_right := by decide +kernel

private def box27924_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram8_left.bind (run row27924Orientation.signs 32 0xa054a562a0626052a291a091a084a17465b392735273635292a1502121303210a7b9b397a2b6ba84a58465b3b8738573b27392735273b753b453ba4363525341a041403121303210b47565b39083527391732173807363525471437132717031))).map Grid.toRows)
private def box27924_13_gram9_run0 : Option (Grid 12) := box27924_13_gram9_run0Rows.map Grid.ofRows
private theorem box27924_13_gram9_run0_eq : (box27924_13_gram8_left.bind (run row27924Orientation.signs 32 0xa054a562a0626052a291a091a084a17465b392735273635292a1502121303210a7b9b397a2b6ba84a58465b3b8738573b27392735273b753b453ba4363525341a041403121303210b47565b39083527391732173807363525471437132717031)) = box27924_13_gram9_run0 := by decide +kernel

private def box27924_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram9_run0.bind (run row27924Orientation.signs 16 0xa054a562a0626052a291a091a084a17465b392735273635292a1502121303210))).map Grid.toRows)
private def box27924_13_gram9_run32 : Option (Grid 12) := box27924_13_gram9_run32Rows.map Grid.ofRows
private theorem box27924_13_gram9_run32_eq : (box27924_13_gram9_run0.bind (run row27924Orientation.signs 16 0xa054a562a0626052a291a091a084a17465b392735273635292a1502121303210)) = box27924_13_gram9_run32 := by decide +kernel

private theorem box27924_13_gram9_run : box27924_13_gram8_left.bind (run row27924Orientation.signs 48 0xa054a562a0626052a291a091a084a17465b392735273635292a1502121303210a7b9b397a2b6ba84a58465b3b8738573b27392735273b753b453ba4363525341a041403121303210b47565b39083527391732173807363525471437132717031) = box27924_13_gram9_run32 :=
  run_from_eq row27924Orientation.signs 32 16 0xa054a562a0626052a291a091a084a17465b392735273635292a1502121303210a7b9b397a2b6ba84a58465b3b8738573b27392735273b753b453ba4363525341a041403121303210b47565b39083527391732173807363525471437132717031 box27924_13_gram9_run0_eq (box27924_13_gram9_run32_eq)

def box27924_13_gram9 : Tree 12 := .close 48 0xa054a562a0626052a291a091a084a17465b392735273635292a1502121303210a7b9b397a2b6ba84a58465b3b8738573b27392735273b753b453ba4363525341a041403121303210b47565b39083527391732173807363525471437132717031
private theorem box27924_13_gram9_checked : box27924_13_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27924_13_gram9_run (by decide +kernel)

private def box27924_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram8_right.bind (run row27924Orientation.signs 32 0x21a882a7a265a574a17465b3a793a392a192635292a12190a740b397a2b663a5ba84a084a17465b3a793b873b273b753a592a192a072a352635292a1a281b451534140312130a7b9a5b9b397a2b6b4754375b175ba84a584a17465b3b87395738573b27392735273b753b4535341a04140313270a7b9ba849083847391738073b453ba43547143717031))).map Grid.toRows)
private def box27924_13_gram10_run0 : Option (Grid 12) := box27924_13_gram10_run0Rows.map Grid.ofRows
private theorem box27924_13_gram10_run0_eq : (box27924_13_gram8_right.bind (run row27924Orientation.signs 32 0x21a882a7a265a574a17465b3a793a392a192635292a12190a740b397a2b663a5ba84a084a17465b3a793b873b273b753a592a192a072a352635292a1a281b451534140312130a7b9a5b9b397a2b6b4754375b175ba84a584a17465b3b87395738573b27392735273b753b4535341a04140313270a7b9ba849083847391738073b453ba43547143717031)) = box27924_13_gram10_run0 := by decide +kernel

private def box27924_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram10_run0.bind (run row27924Orientation.signs 32 0x21a882a7a265a574a17465b3a793a392a192635292a12190a740b397a2b663a5ba84a084a17465b3a793b873b273b753a592a192a072a352635292a1a281b451534140312130a7b9a5b9))).map Grid.toRows)
private def box27924_13_gram10_run32 : Option (Grid 12) := box27924_13_gram10_run32Rows.map Grid.ofRows
private theorem box27924_13_gram10_run32_eq : (box27924_13_gram10_run0.bind (run row27924Orientation.signs 32 0x21a882a7a265a574a17465b3a793a392a192635292a12190a740b397a2b663a5ba84a084a17465b3a793b873b273b753a592a192a072a352635292a1a281b451534140312130a7b9a5b9)) = box27924_13_gram10_run32 := by decide +kernel

private def box27924_13_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram10_run32.bind (run row27924Orientation.signs 5 0x21a882a7a265a574a174))).map Grid.toRows)
private def box27924_13_gram10_run64 : Option (Grid 12) := box27924_13_gram10_run64Rows.map Grid.ofRows
private theorem box27924_13_gram10_run64_eq : (box27924_13_gram10_run32.bind (run row27924Orientation.signs 5 0x21a882a7a265a574a174)) = box27924_13_gram10_run64 := by decide +kernel

private theorem box27924_13_gram10_run : box27924_13_gram8_right.bind (run row27924Orientation.signs 69 0x21a882a7a265a574a17465b3a793a392a192635292a12190a740b397a2b663a5ba84a084a17465b3a793b873b273b753a592a192a072a352635292a1a281b451534140312130a7b9a5b9b397a2b6b4754375b175ba84a584a17465b3b87395738573b27392735273b753b4535341a04140313270a7b9ba849083847391738073b453ba43547143717031) = box27924_13_gram10_run64 :=
  run_from_eq row27924Orientation.signs 32 37 0x21a882a7a265a574a17465b3a793a392a192635292a12190a740b397a2b663a5ba84a084a17465b3a793b873b273b753a592a192a072a352635292a1a281b451534140312130a7b9a5b9b397a2b6b4754375b175ba84a584a17465b3b87395738573b27392735273b753b4535341a04140313270a7b9ba849083847391738073b453ba43547143717031 box27924_13_gram10_run0_eq (run_from_eq row27924Orientation.signs 32 5 0x21a882a7a265a574a17465b3a793a392a192635292a12190a740b397a2b663a5ba84a084a17465b3a793b873b273b753a592a192a072a352635292a1a281b451534140312130a7b9a5b9 box27924_13_gram10_run32_eq (box27924_13_gram10_run64_eq))

def box27924_13_gram10 : Tree 12 := .close 69 0x21a882a7a265a574a17465b3a793a392a192635292a12190a740b397a2b663a5ba84a084a17465b3a793b873b273b753a592a192a072a352635292a1a281b451534140312130a7b9a5b9b397a2b6b4754375b175ba84a584a17465b3b87395738573b27392735273b753b4535341a04140313270a7b9ba849083847391738073b453ba43547143717031
private theorem box27924_13_gram10_checked : box27924_13_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram10_run (by decide +kernel)

def box27924_13_gram8 : Tree 12 := .split 23 0x65b3b873b397b475b75365b263526320b397b2735273b753b25360525341b397a384978352735073b75343717031 1 7 (-121096704348147) box27924_13_gram9 box27924_13_gram10
private theorem box27924_13_gram8_checked : box27924_13_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram8_run box27924_13_gram8_left_eq box27924_13_gram8_right_eq box27924_13_gram9_checked box27924_13_gram10_checked

private def box27924_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram7_right.bind (run row27924Orientation.signs 32 0x21a5a265a574a17465b3a793a562a3526352a29192b6b265a26565b3b27392735273a56296526352a29121303210b397a2b665b3b27392735273b7536352ba9021303210b397a08465b395739173b0738073b75365b2a0414031213063203210b3979783b27352732173b753b2536352437132717031))).map Grid.toRows)
private def box27924_13_gram11_run0 : Option (Grid 12) := box27924_13_gram11_run0Rows.map Grid.ofRows
private theorem box27924_13_gram11_run0_eq : (box27924_13_gram7_right.bind (run row27924Orientation.signs 32 0x21a5a265a574a17465b3a793a562a3526352a29192b6b265a26565b3b27392735273a56296526352a29121303210b397a2b665b3b27392735273b7536352ba9021303210b397a08465b395739173b0738073b75365b2a0414031213063203210b3979783b27352732173b753b2536352437132717031)) = box27924_13_gram11_run0 := by decide +kernel

private def box27924_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram11_run0.bind (run row27924Orientation.signs 27 0x21a5a265a574a17465b3a793a562a3526352a29192b6b265a26565b3b27392735273a56296526352a29121303210b397a2b665b3b273))).map Grid.toRows)
private def box27924_13_gram11_run32 : Option (Grid 12) := box27924_13_gram11_run32Rows.map Grid.ofRows
private theorem box27924_13_gram11_run32_eq : (box27924_13_gram11_run0.bind (run row27924Orientation.signs 27 0x21a5a265a574a17465b3a793a562a3526352a29192b6b265a26565b3b27392735273a56296526352a29121303210b397a2b665b3b273)) = box27924_13_gram11_run32 := by decide +kernel

private theorem box27924_13_gram11_run : box27924_13_gram7_right.bind (run row27924Orientation.signs 59 0x21a5a265a574a17465b3a793a562a3526352a29192b6b265a26565b3b27392735273a56296526352a29121303210b397a2b665b3b27392735273b7536352ba9021303210b397a08465b395739173b0738073b75365b2a0414031213063203210b3979783b27352732173b753b2536352437132717031) = box27924_13_gram11_run32 :=
  run_from_eq row27924Orientation.signs 32 27 0x21a5a265a574a17465b3a793a562a3526352a29192b6b265a26565b3b27392735273a56296526352a29121303210b397a2b665b3b27392735273b7536352ba9021303210b397a08465b395739173b0738073b75365b2a0414031213063203210b3979783b27352732173b753b2536352437132717031 box27924_13_gram11_run0_eq (box27924_13_gram11_run32_eq)

def box27924_13_gram11 : Tree 12 := .close 59 0x21a5a265a574a17465b3a793a562a3526352a29192b6b265a26565b3b27392735273a56296526352a29121303210b397a2b665b3b27392735273b7536352ba9021303210b397a08465b395739173b0738073b75365b2a0414031213063203210b3979783b27352732173b753b2536352437132717031
private theorem box27924_13_gram11_checked : box27924_13_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram11_run (by decide +kernel)

def box27924_13_gram7 : Tree 12 := .split 9 0x915360529573a54153415041403154714371 3 7 (38805313602184) box27924_13_gram8 box27924_13_gram11
private theorem box27924_13_gram7_checked : box27924_13_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram7_run box27924_13_gram7_left_eq box27924_13_gram7_right_eq box27924_13_gram8_checked box27924_13_gram11_checked

def box27924_13_gram5 : Tree 12 := .split 2 0x43509783 1 7 (-129363078335415) box27924_13_gram6 box27924_13_gram7
private theorem box27924_13_gram5_checked : box27924_13_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram5_run box27924_13_gram5_left_eq box27924_13_gram5_right_eq box27924_13_gram6_checked box27924_13_gram7_checked

private def box27924_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram4_right.bind (run row27924Orientation.signs 32 0xa174a154a562a1626152a2815471a541a79061a8a08465b390738073a162a062635261526052713270325032a2817031403186215321435052874375a18465b38573635261528541532150213210528765b38573817263528532653271325321213063208273527360523210527350735321a021213032108672a2812130321097838273217332717031))).map Grid.toRows)
private def box27924_13_gram12_run0 : Option (Grid 12) := box27924_13_gram12_run0Rows.map Grid.ofRows
private theorem box27924_13_gram12_run0_eq : (box27924_13_gram4_right.bind (run row27924Orientation.signs 32 0xa174a154a562a1626152a2815471a541a79061a8a08465b390738073a162a062635261526052713270325032a2817031403186215321435052874375a18465b38573635261528541532150213210528765b38573817263528532653271325321213063208273527360523210527350735321a021213032108672a2812130321097838273217332717031)) = box27924_13_gram12_run0 := by decide +kernel

private def box27924_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram12_run0.bind (run row27924Orientation.signs 32 0xa174a154a562a1626152a2815471a541a79061a8a08465b390738073a162a062635261526052713270325032a2817031403186215321435052874375a18465b385736352615285415321))).map Grid.toRows)
private def box27924_13_gram12_run32 : Option (Grid 12) := box27924_13_gram12_run32Rows.map Grid.ofRows
private theorem box27924_13_gram12_run32_eq : (box27924_13_gram12_run0.bind (run row27924Orientation.signs 32 0xa174a154a562a1626152a2815471a541a79061a8a08465b390738073a162a062635261526052713270325032a2817031403186215321435052874375a18465b385736352615285415321)) = box27924_13_gram12_run32 := by decide +kernel

private def box27924_13_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram12_run32.bind (run row27924Orientation.signs 5 0xa174a154a562a1626152))).map Grid.toRows)
private def box27924_13_gram12_run64 : Option (Grid 12) := box27924_13_gram12_run64Rows.map Grid.ofRows
private theorem box27924_13_gram12_run64_eq : (box27924_13_gram12_run32.bind (run row27924Orientation.signs 5 0xa174a154a562a1626152)) = box27924_13_gram12_run64 := by decide +kernel

private theorem box27924_13_gram12_run : box27924_13_gram4_right.bind (run row27924Orientation.signs 69 0xa174a154a562a1626152a2815471a541a79061a8a08465b390738073a162a062635261526052713270325032a2817031403186215321435052874375a18465b38573635261528541532150213210528765b38573817263528532653271325321213063208273527360523210527350735321a021213032108672a2812130321097838273217332717031) = box27924_13_gram12_run64 :=
  run_from_eq row27924Orientation.signs 32 37 0xa174a154a562a1626152a2815471a541a79061a8a08465b390738073a162a062635261526052713270325032a2817031403186215321435052874375a18465b38573635261528541532150213210528765b38573817263528532653271325321213063208273527360523210527350735321a021213032108672a2812130321097838273217332717031 box27924_13_gram12_run0_eq (run_from_eq row27924Orientation.signs 32 5 0xa174a154a562a1626152a2815471a541a79061a8a08465b390738073a162a062635261526052713270325032a2817031403186215321435052874375a18465b385736352615285415321 box27924_13_gram12_run32_eq (box27924_13_gram12_run64_eq))

def box27924_13_gram12 : Tree 12 := .close 69 0xa174a154a562a1626152a2815471a541a79061a8a08465b390738073a162a062635261526052713270325032a2817031403186215321435052874375a18465b38573635261528541532150213210528765b38573817263528532653271325321213063208273527360523210527350735321a021213032108672a2812130321097838273217332717031
private theorem box27924_13_gram12_checked : box27924_13_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram12_run (by decide +kernel)

def box27924_13_gram4 : Tree 12 := .split 1 0x5471 3 7 (49928335102041) box27924_13_gram5 box27924_13_gram12
private theorem box27924_13_gram4_checked : box27924_13_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_13_gram4_run box27924_13_gram4_left_eq box27924_13_gram4_right_eq box27924_13_gram5_checked box27924_13_gram12_checked

def box27924_13_gram2 : Tree 12 := .split 0 0x0 1 7 (-145895826309951) box27924_13_gram3 box27924_13_gram4
private theorem box27924_13_gram2_checked : box27924_13_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram2_run box27924_13_gram2_left_eq box27924_13_gram2_right_eq box27924_13_gram3_checked box27924_13_gram4_checked

private def box27924_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_13_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27924_13_gram13_run0 : Option (Grid 12) := box27924_13_gram13_run0Rows.map Grid.ofRows
private theorem box27924_13_gram13_run0_eq : (box27924_13_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271)) = box27924_13_gram13_run0 := by decide +kernel

private theorem box27924_13_gram13_run : box27924_13_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271) = box27924_13_gram13_run0 :=
  box27924_13_gram13_run0_eq

def box27924_13_gram13 : Tree 12 := .close 3 0x321021733271
private theorem box27924_13_gram13_checked : box27924_13_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_13_gram13_run (by decide +kernel)

def box27924_13_gram1 : Tree 12 := .split 10 0x5021321021303210923021303210213082713271 3 7 (72174378101755) box27924_13_gram2 box27924_13_gram13
theorem box27924_13_gram1_checked : box27924_13_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_13_gram1_run box27924_13_gram1_left_eq box27924_13_gram1_right_eq box27924_13_gram2_checked box27924_13_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
