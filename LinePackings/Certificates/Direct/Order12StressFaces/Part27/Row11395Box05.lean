module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11395 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11395_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11395Pattern row11395Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11395_5_start : Option (Grid 12) := box11395_5_startRows.map Grid.ofRows
private theorem box11395_5_start_eq : (some (angleStart row11395Pattern row11395Cuts (205635062673177, 206004498580110))) = box11395_5_start := by decide +kernel

private def box11395_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_start.bind (run row11395Orientation.signs 9 0x4031327081434381a1844253814363724381))).map Grid.toRows)
private def box11395_5_gram0_run0 : Option (Grid 12) := box11395_5_gram0_run0Rows.map Grid.ofRows
private theorem box11395_5_gram0_run0_eq : (box11395_5_start.bind (run row11395Orientation.signs 9 0x4031327081434381a1844253814363724381)) = box11395_5_gram0_run0 := by decide +kernel

private theorem box11395_5_gram0_run : box11395_5_start.bind (run row11395Orientation.signs 9 0x4031327081434381a1844253814363724381) = box11395_5_gram0_run0 :=
  box11395_5_gram0_run0_eq

private def box11395_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram0_run0 0 0 3 6 (55545836594040) false).map Grid.toRows)
private def box11395_5_gram0_left : Option (Grid 12) := box11395_5_gram0_leftRows.map Grid.ofRows
private theorem box11395_5_gram0_left_eq : splitChild? row11395Orientation.signs box11395_5_gram0_run0 0 0 3 6 (55545836594040) false = box11395_5_gram0_left := by decide +kernel

private def box11395_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram0_run0 0 0 3 6 (55545836594040) true).map Grid.toRows)
private def box11395_5_gram0_right : Option (Grid 12) := box11395_5_gram0_rightRows.map Grid.ofRows
private theorem box11395_5_gram0_right_eq : splitChild? row11395Orientation.signs box11395_5_gram0_run0 0 0 3 6 (55545836594040) true = box11395_5_gram0_right := by decide +kernel

private theorem box11395_5_gram1_run : box11395_5_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_5_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_5_gram0_left

private def box11395_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram0_left 0 0 3 6 (-19683494398995) false).map Grid.toRows)
private def box11395_5_gram1_left : Option (Grid 12) := box11395_5_gram1_leftRows.map Grid.ofRows
private theorem box11395_5_gram1_left_eq : splitChild? row11395Orientation.signs box11395_5_gram0_left 0 0 3 6 (-19683494398995) false = box11395_5_gram1_left := by decide +kernel

private def box11395_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram0_left 0 0 3 6 (-19683494398995) true).map Grid.toRows)
private def box11395_5_gram1_right : Option (Grid 12) := box11395_5_gram1_rightRows.map Grid.ofRows
private theorem box11395_5_gram1_right_eq : splitChild? row11395Orientation.signs box11395_5_gram0_left 0 0 3 6 (-19683494398995) true = box11395_5_gram1_right := by decide +kernel

private def box11395_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram1_left.bind (run row11395Orientation.signs 4 0xa276327661737653))).map Grid.toRows)
private def box11395_5_gram2_run0 : Option (Grid 12) := box11395_5_gram2_run0Rows.map Grid.ofRows
private theorem box11395_5_gram2_run0_eq : (box11395_5_gram1_left.bind (run row11395Orientation.signs 4 0xa276327661737653)) = box11395_5_gram2_run0 := by decide +kernel

private theorem box11395_5_gram2_run : box11395_5_gram1_left.bind (run row11395Orientation.signs 4 0xa276327661737653) = box11395_5_gram2_run0 :=
  box11395_5_gram2_run0_eq

private def box11395_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram2_run0 0 0 2 3 (58999870364232) false).map Grid.toRows)
private def box11395_5_gram2_left : Option (Grid 12) := box11395_5_gram2_leftRows.map Grid.ofRows
private theorem box11395_5_gram2_left_eq : splitChild? row11395Orientation.signs box11395_5_gram2_run0 0 0 2 3 (58999870364232) false = box11395_5_gram2_left := by decide +kernel

private def box11395_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram2_run0 0 0 2 3 (58999870364232) true).map Grid.toRows)
private def box11395_5_gram2_right : Option (Grid 12) := box11395_5_gram2_rightRows.map Grid.ofRows
private theorem box11395_5_gram2_right_eq : splitChild? row11395Orientation.signs box11395_5_gram2_run0 0 0 2 3 (58999870364232) true = box11395_5_gram2_right := by decide +kernel

private def box11395_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram2_left.bind (run row11395Orientation.signs 32 0x64b9b4a996b893a861a721a793b692a6a276a475a365b38486537653745342536543b4326432432164b9b4a9a475847574534253b4327432432142534321425343214253ba72a271436164a992b861a721a7b263b37264527132a271a480421021a7a076b263b372a17271327081a271a07160314031a583b26381434361817064a961a721a7a365a583b372a1726452a480421096b8a076a365a583b2638653713261327081a271a071a031603140314321817061a721a7b376b276a276a365a58365737653a582b372a3726372a1726172865271327032a271421021a7a276728576538253a17265326032a27182712130))).map Grid.toRows)
private def box11395_5_gram3_run0 : Option (Grid 12) := box11395_5_gram3_run0Rows.map Grid.ofRows
private theorem box11395_5_gram3_run0_eq : (box11395_5_gram2_left.bind (run row11395Orientation.signs 32 0x64b9b4a996b893a861a721a793b692a6a276a475a365b38486537653745342536543b4326432432164b9b4a9a475847574534253b4327432432142534321425343214253ba72a271436164a992b861a721a7b263b37264527132a271a480421021a7a076b263b372a17271327081a271a07160314031a583b26381434361817064a961a721a7a365a583b372a1726452a480421096b8a076a365a583b2638653713261327081a271a071a031603140314321817061a721a7b376b276a276a365a58365737653a582b372a3726372a1726172865271327032a271421021a7a276728576538253a17265326032a27182712130)) = box11395_5_gram3_run0 := by decide +kernel

private def box11395_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram3_run0.bind (run row11395Orientation.signs 32 0x64b9b4a996b893a861a721a793b692a6a276a475a365b38486537653745342536543b4326432432164b9b4a9a475847574534253b4327432432142534321425343214253ba72a271436164a992b861a721a7b263b37264527132a271a480421021a7a076b263b372a17271327081a271a07160314031a583b26381434361817064a961a721a7a365a583b372a1726452a480421096b8a076a365a583b2638653713261327081a271a071a031603140314321))).map Grid.toRows)
private def box11395_5_gram3_run32 : Option (Grid 12) := box11395_5_gram3_run32Rows.map Grid.ofRows
private theorem box11395_5_gram3_run32_eq : (box11395_5_gram3_run0.bind (run row11395Orientation.signs 32 0x64b9b4a996b893a861a721a793b692a6a276a475a365b38486537653745342536543b4326432432164b9b4a9a475847574534253b4327432432142534321425343214253ba72a271436164a992b861a721a7b263b37264527132a271a480421021a7a076b263b372a17271327081a271a07160314031a583b26381434361817064a961a721a7a365a583b372a1726452a480421096b8a076a365a583b2638653713261327081a271a071a031603140314321)) = box11395_5_gram3_run32 := by decide +kernel

private def box11395_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram3_run32.bind (run row11395Orientation.signs 32 0x64b9b4a996b893a861a721a793b692a6a276a475a365b38486537653745342536543b4326432432164b9b4a9a475847574534253b4327432432142534321425343214253ba72a271436164a992b861a721a7b263b37264527132a271a480421021a7a076b263b372a17271327081a271a071))).map Grid.toRows)
private def box11395_5_gram3_run64 : Option (Grid 12) := box11395_5_gram3_run64Rows.map Grid.ofRows
private theorem box11395_5_gram3_run64_eq : (box11395_5_gram3_run32.bind (run row11395Orientation.signs 32 0x64b9b4a996b893a861a721a793b692a6a276a475a365b38486537653745342536543b4326432432164b9b4a9a475847574534253b4327432432142534321425343214253ba72a271436164a992b861a721a7b263b37264527132a271a480421021a7a076b263b372a17271327081a271a071)) = box11395_5_gram3_run64 := by decide +kernel

private def box11395_5_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram3_run64.bind (run row11395Orientation.signs 25 0x64b9b4a996b893a861a721a793b692a6a276a475a365b38486537653745342536543b4326432432164b9b4a9a47584757453))).map Grid.toRows)
private def box11395_5_gram3_run96 : Option (Grid 12) := box11395_5_gram3_run96Rows.map Grid.ofRows
private theorem box11395_5_gram3_run96_eq : (box11395_5_gram3_run64.bind (run row11395Orientation.signs 25 0x64b9b4a996b893a861a721a793b692a6a276a475a365b38486537653745342536543b4326432432164b9b4a9a47584757453)) = box11395_5_gram3_run96 := by decide +kernel

private theorem box11395_5_gram3_run : box11395_5_gram2_left.bind (run row11395Orientation.signs 121 0x64b9b4a996b893a861a721a793b692a6a276a475a365b38486537653745342536543b4326432432164b9b4a9a475847574534253b4327432432142534321425343214253ba72a271436164a992b861a721a7b263b37264527132a271a480421021a7a076b263b372a17271327081a271a07160314031a583b26381434361817064a961a721a7a365a583b372a1726452a480421096b8a076a365a583b2638653713261327081a271a071a031603140314321817061a721a7b376b276a276a365a58365737653a582b372a3726372a1726172865271327032a271421021a7a276728576538253a17265326032a27182712130) = box11395_5_gram3_run96 :=
  run_from_eq row11395Orientation.signs 32 89 0x64b9b4a996b893a861a721a793b692a6a276a475a365b38486537653745342536543b4326432432164b9b4a9a475847574534253b4327432432142534321425343214253ba72a271436164a992b861a721a7b263b37264527132a271a480421021a7a076b263b372a17271327081a271a07160314031a583b26381434361817064a961a721a7a365a583b372a1726452a480421096b8a076a365a583b2638653713261327081a271a071a031603140314321817061a721a7b376b276a276a365a58365737653a582b372a3726372a1726172865271327032a271421021a7a276728576538253a17265326032a27182712130 box11395_5_gram3_run0_eq (run_from_eq row11395Orientation.signs 32 57 0x64b9b4a996b893a861a721a793b692a6a276a475a365b38486537653745342536543b4326432432164b9b4a9a475847574534253b4327432432142534321425343214253ba72a271436164a992b861a721a7b263b37264527132a271a480421021a7a076b263b372a17271327081a271a07160314031a583b26381434361817064a961a721a7a365a583b372a1726452a480421096b8a076a365a583b2638653713261327081a271a071a031603140314321 box11395_5_gram3_run32_eq (run_from_eq row11395Orientation.signs 32 25 0x64b9b4a996b893a861a721a793b692a6a276a475a365b38486537653745342536543b4326432432164b9b4a9a475847574534253b4327432432142534321425343214253ba72a271436164a992b861a721a7b263b37264527132a271a480421021a7a076b263b372a17271327081a271a071 box11395_5_gram3_run64_eq (box11395_5_gram3_run96_eq)))

private def box11395_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram3_run96 0 0 3 6 (-53657391600236) false).map Grid.toRows)
private def box11395_5_gram3_left : Option (Grid 12) := box11395_5_gram3_leftRows.map Grid.ofRows
private theorem box11395_5_gram3_left_eq : splitChild? row11395Orientation.signs box11395_5_gram3_run96 0 0 3 6 (-53657391600236) false = box11395_5_gram3_left := by decide +kernel

private def box11395_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram3_run96 0 0 3 6 (-53657391600236) true).map Grid.toRows)
private def box11395_5_gram3_right : Option (Grid 12) := box11395_5_gram3_rightRows.map Grid.ofRows
private theorem box11395_5_gram3_right_eq : splitChild? row11395Orientation.signs box11395_5_gram3_run96 0 0 3 6 (-53657391600236) true = box11395_5_gram3_right := by decide +kernel

private def box11395_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram3_left.bind (run row11395Orientation.signs 3 0x635465734321))).map Grid.toRows)
private def box11395_5_gram4_run0 : Option (Grid 12) := box11395_5_gram4_run0Rows.map Grid.ofRows
private theorem box11395_5_gram4_run0_eq : (box11395_5_gram3_left.bind (run row11395Orientation.signs 3 0x635465734321)) = box11395_5_gram4_run0 := by decide +kernel

private theorem box11395_5_gram4_run : box11395_5_gram3_left.bind (run row11395Orientation.signs 3 0x635465734321) = box11395_5_gram4_run0 :=
  box11395_5_gram4_run0_eq

def box11395_5_gram4 : Tree 12 := .close 3 0x635465734321
private theorem box11395_5_gram4_checked : box11395_5_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box11395_5_gram4_run (by decide +kernel)

private def box11395_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram3_right.bind (run row11395Orientation.signs 15 0x216561945164615451636453654391439342653264326132436121303210))).map Grid.toRows)
private def box11395_5_gram5_run0 : Option (Grid 12) := box11395_5_gram5_run0Rows.map Grid.ofRows
private theorem box11395_5_gram5_run0_eq : (box11395_5_gram3_right.bind (run row11395Orientation.signs 15 0x216561945164615451636453654391439342653264326132436121303210)) = box11395_5_gram5_run0 := by decide +kernel

private theorem box11395_5_gram5_run : box11395_5_gram3_right.bind (run row11395Orientation.signs 15 0x216561945164615451636453654391439342653264326132436121303210) = box11395_5_gram5_run0 :=
  box11395_5_gram5_run0_eq

def box11395_5_gram5 : Tree 12 := .close 15 0x216561945164615451636453654391439342653264326132436121303210
private theorem box11395_5_gram5_checked : box11395_5_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box11395_5_gram5_run (by decide +kernel)

def box11395_5_gram3 : Tree 12 := .split 121 0x64b9b4a996b893a861a721a793b692a6a276a475a365b38486537653745342536543b4326432432164b9b4a9a475847574534253b4327432432142534321425343214253ba72a271436164a992b861a721a7b263b37264527132a271a480421021a7a076b263b372a17271327081a271a07160314031a583b26381434361817064a961a721a7a365a583b372a1726452a480421096b8a076a365a583b2638653713261327081a271a071a031603140314321817061a721a7b376b276a276a365a58365737653a582b372a3726372a1726172865271327032a271421021a7a276728576538253a17265326032a27182712130 3 6 (-53657391600236) box11395_5_gram4 box11395_5_gram5
private theorem box11395_5_gram3_checked : box11395_5_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11395_5_gram3_run box11395_5_gram3_left_eq box11395_5_gram3_right_eq box11395_5_gram4_checked box11395_5_gram5_checked

private def box11395_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_5_gram6_run0 : Option (Grid 12) := box11395_5_gram6_run0Rows.map Grid.ofRows
private theorem box11395_5_gram6_run0_eq : (box11395_5_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_5_gram6_run0 := by decide +kernel

private theorem box11395_5_gram6_run : box11395_5_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_5_gram6_run0 :=
  box11395_5_gram6_run0_eq

def box11395_5_gram6 : Tree 12 := .close 3 0x304140212130
private theorem box11395_5_gram6_checked : box11395_5_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box11395_5_gram6_run (by decide +kernel)

def box11395_5_gram2 : Tree 12 := .split 4 0xa276327661737653 2 3 (58999870364232) box11395_5_gram3 box11395_5_gram6
private theorem box11395_5_gram2_checked : box11395_5_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11395_5_gram2_run box11395_5_gram2_left_eq box11395_5_gram2_right_eq box11395_5_gram3_checked box11395_5_gram6_checked

private theorem box11395_5_gram7_run : box11395_5_gram1_right.bind (run row11395Orientation.signs 0 0x0) = box11395_5_gram1_right :=
  run_from_zero row11395Orientation.signs 0 box11395_5_gram1_right

private def box11395_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram1_right 0 0 2 3 (79422753934833) false).map Grid.toRows)
private def box11395_5_gram7_left : Option (Grid 12) := box11395_5_gram7_leftRows.map Grid.ofRows
private theorem box11395_5_gram7_left_eq : splitChild? row11395Orientation.signs box11395_5_gram1_right 0 0 2 3 (79422753934833) false = box11395_5_gram7_left := by decide +kernel

private def box11395_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram1_right 0 0 2 3 (79422753934833) true).map Grid.toRows)
private def box11395_5_gram7_right : Option (Grid 12) := box11395_5_gram7_rightRows.map Grid.ofRows
private theorem box11395_5_gram7_right_eq : splitChild? row11395Orientation.signs box11395_5_gram1_right 0 0 2 3 (79422753934833) true = box11395_5_gram7_right := by decide +kernel

private def box11395_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram7_left.bind (run row11395Orientation.signs 3 0x603282712130))).map Grid.toRows)
private def box11395_5_gram8_run0 : Option (Grid 12) := box11395_5_gram8_run0Rows.map Grid.ofRows
private theorem box11395_5_gram8_run0_eq : (box11395_5_gram7_left.bind (run row11395Orientation.signs 3 0x603282712130)) = box11395_5_gram8_run0 := by decide +kernel

private theorem box11395_5_gram8_run : box11395_5_gram7_left.bind (run row11395Orientation.signs 3 0x603282712130) = box11395_5_gram8_run0 :=
  box11395_5_gram8_run0_eq

private def box11395_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram8_run0 0 0 3 6 (17931171097522) false).map Grid.toRows)
private def box11395_5_gram8_left : Option (Grid 12) := box11395_5_gram8_leftRows.map Grid.ofRows
private theorem box11395_5_gram8_left_eq : splitChild? row11395Orientation.signs box11395_5_gram8_run0 0 0 3 6 (17931171097522) false = box11395_5_gram8_left := by decide +kernel

private def box11395_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram8_run0 0 0 3 6 (17931171097522) true).map Grid.toRows)
private def box11395_5_gram8_right : Option (Grid 12) := box11395_5_gram8_rightRows.map Grid.ofRows
private theorem box11395_5_gram8_right_eq : splitChild? row11395Orientation.signs box11395_5_gram8_run0 0 0 3 6 (17931171097522) true = box11395_5_gram8_right := by decide +kernel

private theorem box11395_5_gram9_run : box11395_5_gram8_left.bind (run row11395Orientation.signs 0 0x0) = box11395_5_gram8_left :=
  run_from_zero row11395Orientation.signs 0 box11395_5_gram8_left

private def box11395_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram8_left 0 0 2 3 (49203154086259) false).map Grid.toRows)
private def box11395_5_gram9_left : Option (Grid 12) := box11395_5_gram9_leftRows.map Grid.ofRows
private theorem box11395_5_gram9_left_eq : splitChild? row11395Orientation.signs box11395_5_gram8_left 0 0 2 3 (49203154086259) false = box11395_5_gram9_left := by decide +kernel

private def box11395_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram8_left 0 0 2 3 (49203154086259) true).map Grid.toRows)
private def box11395_5_gram9_right : Option (Grid 12) := box11395_5_gram9_rightRows.map Grid.ofRows
private theorem box11395_5_gram9_right_eq : splitChild? row11395Orientation.signs box11395_5_gram8_left 0 0 2 3 (49203154086259) true = box11395_5_gram9_right := by decide +kernel

private def box11395_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram9_left.bind (run row11395Orientation.signs 32 0x304140b843a8a4b9b4a9a475a365a583ba72b072b4807480a365b084a583b263b063b372a2714031a365a583b263b37243818170a365a583b263b372a172a36271327032a271a586b276a2767285865376538253653260322130))).map Grid.toRows)
private def box11395_5_gram10_run0 : Option (Grid 12) := box11395_5_gram10_run0Rows.map Grid.ofRows
private theorem box11395_5_gram10_run0_eq : (box11395_5_gram9_left.bind (run row11395Orientation.signs 32 0x304140b843a8a4b9b4a9a475a365a583ba72b072b4807480a365b084a583b263b063b372a2714031a365a583b263b37243818170a365a583b263b372a172a36271327032a271a586b276a2767285865376538253653260322130)) = box11395_5_gram10_run0 := by decide +kernel

private def box11395_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram10_run0.bind (run row11395Orientation.signs 13 0x304140b843a8a4b9b4a9a475a365a583ba72b072b4807480a365))).map Grid.toRows)
private def box11395_5_gram10_run32 : Option (Grid 12) := box11395_5_gram10_run32Rows.map Grid.ofRows
private theorem box11395_5_gram10_run32_eq : (box11395_5_gram10_run0.bind (run row11395Orientation.signs 13 0x304140b843a8a4b9b4a9a475a365a583ba72b072b4807480a365)) = box11395_5_gram10_run32 := by decide +kernel

private theorem box11395_5_gram10_run : box11395_5_gram9_left.bind (run row11395Orientation.signs 45 0x304140b843a8a4b9b4a9a475a365a583ba72b072b4807480a365b084a583b263b063b372a2714031a365a583b263b37243818170a365a583b263b372a172a36271327032a271a586b276a2767285865376538253653260322130) = box11395_5_gram10_run32 :=
  run_from_eq row11395Orientation.signs 32 13 0x304140b843a8a4b9b4a9a475a365a583ba72b072b4807480a365b084a583b263b063b372a2714031a365a583b263b37243818170a365a583b263b372a172a36271327032a271a586b276a2767285865376538253653260322130 box11395_5_gram10_run0_eq (box11395_5_gram10_run32_eq)

def box11395_5_gram10 : Tree 12 := .close 45 0x304140b843a8a4b9b4a9a475a365a583ba72b072b4807480a365b084a583b263b063b372a2714031a365a583b263b37243818170a365a583b263b372a172a36271327032a271a586b276a2767285865376538253653260322130
private theorem box11395_5_gram10_checked : box11395_5_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box11395_5_gram10_run (by decide +kernel)

private def box11395_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_5_gram11_run0 : Option (Grid 12) := box11395_5_gram11_run0Rows.map Grid.ofRows
private theorem box11395_5_gram11_run0_eq : (box11395_5_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_5_gram11_run0 := by decide +kernel

private theorem box11395_5_gram11_run : box11395_5_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_5_gram11_run0 :=
  box11395_5_gram11_run0_eq

def box11395_5_gram11 : Tree 12 := .close 3 0x304140212130
private theorem box11395_5_gram11_checked : box11395_5_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box11395_5_gram11_run (by decide +kernel)

def box11395_5_gram9 : Tree 12 := .split 0 0x0 2 3 (49203154086259) box11395_5_gram10 box11395_5_gram11
private theorem box11395_5_gram9_checked : box11395_5_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box11395_5_gram9_run box11395_5_gram9_left_eq box11395_5_gram9_right_eq box11395_5_gram10_checked box11395_5_gram11_checked

private def box11395_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram8_right.bind (run row11395Orientation.signs 1 0x6130))).map Grid.toRows)
private def box11395_5_gram12_run0 : Option (Grid 12) := box11395_5_gram12_run0Rows.map Grid.ofRows
private theorem box11395_5_gram12_run0_eq : (box11395_5_gram8_right.bind (run row11395Orientation.signs 1 0x6130)) = box11395_5_gram12_run0 := by decide +kernel

private theorem box11395_5_gram12_run : box11395_5_gram8_right.bind (run row11395Orientation.signs 1 0x6130) = box11395_5_gram12_run0 :=
  box11395_5_gram12_run0_eq

private def box11395_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram12_run0 0 0 2 3 (49203154086259) false).map Grid.toRows)
private def box11395_5_gram12_left : Option (Grid 12) := box11395_5_gram12_leftRows.map Grid.ofRows
private theorem box11395_5_gram12_left_eq : splitChild? row11395Orientation.signs box11395_5_gram12_run0 0 0 2 3 (49203154086259) false = box11395_5_gram12_left := by decide +kernel

private def box11395_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram12_run0 0 0 2 3 (49203154086259) true).map Grid.toRows)
private def box11395_5_gram12_right : Option (Grid 12) := box11395_5_gram12_rightRows.map Grid.ofRows
private theorem box11395_5_gram12_right_eq : splitChild? row11395Orientation.signs box11395_5_gram12_run0 0 0 2 3 (49203154086259) true = box11395_5_gram12_right := by decide +kernel

private def box11395_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram12_left.bind (run row11395Orientation.signs 32 0xb4a9a486846586a464b3b4536453ba72b372b5324310a4b940b880b3b563b263ba72b372b072a2714031b480431040b8b475b084b563b263b372a172b0724031b4807480b263b063b372713270324381b276728581638653765382536452653261322130))).map Grid.toRows)
private def box11395_5_gram13_run0 : Option (Grid 12) := box11395_5_gram13_run0Rows.map Grid.ofRows
private theorem box11395_5_gram13_run0_eq : (box11395_5_gram12_left.bind (run row11395Orientation.signs 32 0xb4a9a486846586a464b3b4536453ba72b372b5324310a4b940b880b3b563b263ba72b372b072a2714031b480431040b8b475b084b563b263b372a172b0724031b4807480b263b063b372713270324381b276728581638653765382536452653261322130)) = box11395_5_gram13_run0 := by decide +kernel

private def box11395_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram13_run0.bind (run row11395Orientation.signs 18 0xb4a9a486846586a464b3b4536453ba72b372b5324310a4b940b880b3b563b263ba72b372))).map Grid.toRows)
private def box11395_5_gram13_run32 : Option (Grid 12) := box11395_5_gram13_run32Rows.map Grid.ofRows
private theorem box11395_5_gram13_run32_eq : (box11395_5_gram13_run0.bind (run row11395Orientation.signs 18 0xb4a9a486846586a464b3b4536453ba72b372b5324310a4b940b880b3b563b263ba72b372)) = box11395_5_gram13_run32 := by decide +kernel

private theorem box11395_5_gram13_run : box11395_5_gram12_left.bind (run row11395Orientation.signs 50 0xb4a9a486846586a464b3b4536453ba72b372b5324310a4b940b880b3b563b263ba72b372b072a2714031b480431040b8b475b084b563b263b372a172b0724031b4807480b263b063b372713270324381b276728581638653765382536452653261322130) = box11395_5_gram13_run32 :=
  run_from_eq row11395Orientation.signs 32 18 0xb4a9a486846586a464b3b4536453ba72b372b5324310a4b940b880b3b563b263ba72b372b072a2714031b480431040b8b475b084b563b263b372a172b0724031b4807480b263b063b372713270324381b276728581638653765382536452653261322130 box11395_5_gram13_run0_eq (box11395_5_gram13_run32_eq)

def box11395_5_gram13 : Tree 12 := .close 50 0xb4a9a486846586a464b3b4536453ba72b372b5324310a4b940b880b3b563b263ba72b372b072a2714031b480431040b8b475b084b563b263b372a172b0724031b4807480b263b063b372713270324381b276728581638653765382536452653261322130
private theorem box11395_5_gram13_checked : box11395_5_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box11395_5_gram13_run (by decide +kernel)

private def box11395_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram12_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_5_gram14_run0 : Option (Grid 12) := box11395_5_gram14_run0Rows.map Grid.ofRows
private theorem box11395_5_gram14_run0_eq : (box11395_5_gram12_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_5_gram14_run0 := by decide +kernel

private theorem box11395_5_gram14_run : box11395_5_gram12_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_5_gram14_run0 :=
  box11395_5_gram14_run0_eq

def box11395_5_gram14 : Tree 12 := .close 3 0x304140212130
private theorem box11395_5_gram14_checked : box11395_5_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box11395_5_gram14_run (by decide +kernel)

def box11395_5_gram12 : Tree 12 := .split 1 0x6130 2 3 (49203154086259) box11395_5_gram13 box11395_5_gram14
private theorem box11395_5_gram12_checked : box11395_5_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box11395_5_gram12_run box11395_5_gram12_left_eq box11395_5_gram12_right_eq box11395_5_gram13_checked box11395_5_gram14_checked

def box11395_5_gram8 : Tree 12 := .split 3 0x603282712130 3 6 (17931171097522) box11395_5_gram9 box11395_5_gram12
private theorem box11395_5_gram8_checked : box11395_5_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box11395_5_gram8_run box11395_5_gram8_left_eq box11395_5_gram8_right_eq box11395_5_gram9_checked box11395_5_gram12_checked

private def box11395_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_5_gram15_run0 : Option (Grid 12) := box11395_5_gram15_run0Rows.map Grid.ofRows
private theorem box11395_5_gram15_run0_eq : (box11395_5_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_5_gram15_run0 := by decide +kernel

private theorem box11395_5_gram15_run : box11395_5_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_5_gram15_run0 :=
  box11395_5_gram15_run0_eq

def box11395_5_gram15 : Tree 12 := .close 3 0x304140212130
private theorem box11395_5_gram15_checked : box11395_5_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box11395_5_gram15_run (by decide +kernel)

def box11395_5_gram7 : Tree 12 := .split 0 0x0 2 3 (79422753934833) box11395_5_gram8 box11395_5_gram15
private theorem box11395_5_gram7_checked : box11395_5_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_5_gram7_run box11395_5_gram7_left_eq box11395_5_gram7_right_eq box11395_5_gram8_checked box11395_5_gram15_checked

def box11395_5_gram1 : Tree 12 := .split 0 0x0 3 6 (-19683494398995) box11395_5_gram2 box11395_5_gram7
private theorem box11395_5_gram1_checked : box11395_5_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_5_gram1_run box11395_5_gram1_left_eq box11395_5_gram1_right_eq box11395_5_gram2_checked box11395_5_gram7_checked

private theorem box11395_5_gram16_run : box11395_5_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_5_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_5_gram0_right

private def box11395_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram0_right 0 0 3 6 (130775167587075) false).map Grid.toRows)
private def box11395_5_gram16_left : Option (Grid 12) := box11395_5_gram16_leftRows.map Grid.ofRows
private theorem box11395_5_gram16_left_eq : splitChild? row11395Orientation.signs box11395_5_gram0_right 0 0 3 6 (130775167587075) false = box11395_5_gram16_left := by decide +kernel

private def box11395_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram0_right 0 0 3 6 (130775167587075) true).map Grid.toRows)
private def box11395_5_gram16_right : Option (Grid 12) := box11395_5_gram16_rightRows.map Grid.ofRows
private theorem box11395_5_gram16_right_eq : splitChild? row11395Orientation.signs box11395_5_gram0_right 0 0 3 6 (130775167587075) true = box11395_5_gram16_right := by decide +kernel

private theorem box11395_5_gram17_run : box11395_5_gram16_left.bind (run row11395Orientation.signs 0 0x0) = box11395_5_gram16_left :=
  run_from_zero row11395Orientation.signs 0 box11395_5_gram16_left

private def box11395_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram16_left 0 0 2 3 (79422753934833) false).map Grid.toRows)
private def box11395_5_gram17_left : Option (Grid 12) := box11395_5_gram17_leftRows.map Grid.ofRows
private theorem box11395_5_gram17_left_eq : splitChild? row11395Orientation.signs box11395_5_gram16_left 0 0 2 3 (79422753934833) false = box11395_5_gram17_left := by decide +kernel

private def box11395_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram16_left 0 0 2 3 (79422753934833) true).map Grid.toRows)
private def box11395_5_gram17_right : Option (Grid 12) := box11395_5_gram17_rightRows.map Grid.ofRows
private theorem box11395_5_gram17_right_eq : splitChild? row11395Orientation.signs box11395_5_gram16_left 0 0 2 3 (79422753934833) true = box11395_5_gram17_right := by decide +kernel

private def box11395_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram17_left.bind (run row11395Orientation.signs 5 0x65727632728582538273))).map Grid.toRows)
private def box11395_5_gram18_run0 : Option (Grid 12) := box11395_5_gram18_run0Rows.map Grid.ofRows
private theorem box11395_5_gram18_run0_eq : (box11395_5_gram17_left.bind (run row11395Orientation.signs 5 0x65727632728582538273)) = box11395_5_gram18_run0 := by decide +kernel

private theorem box11395_5_gram18_run : box11395_5_gram17_left.bind (run row11395Orientation.signs 5 0x65727632728582538273) = box11395_5_gram18_run0 :=
  box11395_5_gram18_run0_eq

private def box11395_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram18_run0 0 0 3 6 (93160502090557) false).map Grid.toRows)
private def box11395_5_gram18_left : Option (Grid 12) := box11395_5_gram18_leftRows.map Grid.ofRows
private theorem box11395_5_gram18_left_eq : splitChild? row11395Orientation.signs box11395_5_gram18_run0 0 0 3 6 (93160502090557) false = box11395_5_gram18_left := by decide +kernel

private def box11395_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram18_run0 0 0 3 6 (93160502090557) true).map Grid.toRows)
private def box11395_5_gram18_right : Option (Grid 12) := box11395_5_gram18_rightRows.map Grid.ofRows
private theorem box11395_5_gram18_right_eq : splitChild? row11395Orientation.signs box11395_5_gram18_run0 0 0 3 6 (93160502090557) true = box11395_5_gram18_right := by decide +kernel

private def box11395_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram18_left.bind (run row11395Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37676536532))).map Grid.toRows)
private def box11395_5_gram19_run0 : Option (Grid 12) := box11395_5_gram19_run0Rows.map Grid.ofRows
private theorem box11395_5_gram19_run0_eq : (box11395_5_gram18_left.bind (run row11395Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37676536532)) = box11395_5_gram19_run0 := by decide +kernel

private theorem box11395_5_gram19_run : box11395_5_gram18_left.bind (run row11395Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37676536532) = box11395_5_gram19_run0 :=
  box11395_5_gram19_run0_eq

private def box11395_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram19_run0 0 0 2 3 (49203154086259) false).map Grid.toRows)
private def box11395_5_gram19_left : Option (Grid 12) := box11395_5_gram19_leftRows.map Grid.ofRows
private theorem box11395_5_gram19_left_eq : splitChild? row11395Orientation.signs box11395_5_gram19_run0 0 0 2 3 (49203154086259) false = box11395_5_gram19_left := by decide +kernel

private def box11395_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram19_run0 0 0 2 3 (49203154086259) true).map Grid.toRows)
private def box11395_5_gram19_right : Option (Grid 12) := box11395_5_gram19_rightRows.map Grid.ofRows
private theorem box11395_5_gram19_right_eq : splitChild? row11395Orientation.signs box11395_5_gram19_run0 0 0 2 3 (49203154086259) true = box11395_5_gram19_right := by decide +kernel

private def box11395_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram19_left.bind (run row11395Orientation.signs 32 0xb19491b2b432b1329241431040b892b691a4b1944253b372a172b072b43240314310a4b940b891a4a28480b3b263b4534253ba72b372b07240314310a4b942b840b8b563b263ba72b372b072b480b084b263b372a172b07271327032a2867285b26386538253b37265322130))).map Grid.toRows)
private def box11395_5_gram20_run0 : Option (Grid 12) := box11395_5_gram20_run0Rows.map Grid.ofRows
private theorem box11395_5_gram20_run0_eq : (box11395_5_gram19_left.bind (run row11395Orientation.signs 32 0xb19491b2b432b1329241431040b892b691a4b1944253b372a172b072b43240314310a4b940b891a4a28480b3b263b4534253ba72b372b07240314310a4b942b840b8b563b263ba72b372b072b480b084b263b372a172b07271327032a2867285b26386538253b37265322130)) = box11395_5_gram20_run0 := by decide +kernel

private def box11395_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram20_run0.bind (run row11395Orientation.signs 22 0xb19491b2b432b1329241431040b892b691a4b1944253b372a172b072b43240314310a4b940b891a4a28480b3))).map Grid.toRows)
private def box11395_5_gram20_run32 : Option (Grid 12) := box11395_5_gram20_run32Rows.map Grid.ofRows
private theorem box11395_5_gram20_run32_eq : (box11395_5_gram20_run0.bind (run row11395Orientation.signs 22 0xb19491b2b432b1329241431040b892b691a4b1944253b372a172b072b43240314310a4b940b891a4a28480b3)) = box11395_5_gram20_run32 := by decide +kernel

private theorem box11395_5_gram20_run : box11395_5_gram19_left.bind (run row11395Orientation.signs 54 0xb19491b2b432b1329241431040b892b691a4b1944253b372a172b072b43240314310a4b940b891a4a28480b3b263b4534253ba72b372b07240314310a4b942b840b8b563b263ba72b372b072b480b084b263b372a172b07271327032a2867285b26386538253b37265322130) = box11395_5_gram20_run32 :=
  run_from_eq row11395Orientation.signs 32 22 0xb19491b2b432b1329241431040b892b691a4b1944253b372a172b072b43240314310a4b940b891a4a28480b3b263b4534253ba72b372b07240314310a4b942b840b8b563b263ba72b372b072b480b084b263b372a172b07271327032a2867285b26386538253b37265322130 box11395_5_gram20_run0_eq (box11395_5_gram20_run32_eq)

def box11395_5_gram20 : Tree 12 := .close 54 0xb19491b2b432b1329241431040b892b691a4b1944253b372a172b072b43240314310a4b940b891a4a28480b3b263b4534253ba72b372b07240314310a4b942b840b8b563b263ba72b372b072b480b084b263b372a172b07271327032a2867285b26386538253b37265322130
private theorem box11395_5_gram20_checked : box11395_5_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box11395_5_gram20_run (by decide +kernel)

private def box11395_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_5_gram21_run0 : Option (Grid 12) := box11395_5_gram21_run0Rows.map Grid.ofRows
private theorem box11395_5_gram21_run0_eq : (box11395_5_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_5_gram21_run0 := by decide +kernel

private theorem box11395_5_gram21_run : box11395_5_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_5_gram21_run0 :=
  box11395_5_gram21_run0_eq

def box11395_5_gram21 : Tree 12 := .close 3 0x304140212130
private theorem box11395_5_gram21_checked : box11395_5_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box11395_5_gram21_run (by decide +kernel)

def box11395_5_gram19 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b37676536532 2 3 (49203154086259) box11395_5_gram20 box11395_5_gram21
private theorem box11395_5_gram19_checked : box11395_5_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box11395_5_gram19_run box11395_5_gram19_left_eq box11395_5_gram19_right_eq box11395_5_gram20_checked box11395_5_gram21_checked

private def box11395_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram18_right.bind (run row11395Orientation.signs 5 0xb2767653653265727632))).map Grid.toRows)
private def box11395_5_gram22_run0 : Option (Grid 12) := box11395_5_gram22_run0Rows.map Grid.ofRows
private theorem box11395_5_gram22_run0_eq : (box11395_5_gram18_right.bind (run row11395Orientation.signs 5 0xb2767653653265727632)) = box11395_5_gram22_run0 := by decide +kernel

private theorem box11395_5_gram22_run : box11395_5_gram18_right.bind (run row11395Orientation.signs 5 0xb2767653653265727632) = box11395_5_gram22_run0 :=
  box11395_5_gram22_run0_eq

private def box11395_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram22_run0 0 0 2 3 (49203154086259) false).map Grid.toRows)
private def box11395_5_gram22_left : Option (Grid 12) := box11395_5_gram22_leftRows.map Grid.ofRows
private theorem box11395_5_gram22_left_eq : splitChild? row11395Orientation.signs box11395_5_gram22_run0 0 0 2 3 (49203154086259) false = box11395_5_gram22_left := by decide +kernel

private def box11395_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram22_run0 0 0 2 3 (49203154086259) true).map Grid.toRows)
private def box11395_5_gram22_right : Option (Grid 12) := box11395_5_gram22_rightRows.map Grid.ofRows
private theorem box11395_5_gram22_right_eq : splitChild? row11395Orientation.signs box11395_5_gram22_run0 0 0 2 3 (49203154086259) true = box11395_5_gram22_right := by decide +kernel

private def box11395_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram22_left.bind (run row11395Orientation.signs 13 0x32b6b285b375b573b563b372b3627285b2638253b372b3626532))).map Grid.toRows)
private def box11395_5_gram23_run0 : Option (Grid 12) := box11395_5_gram23_run0Rows.map Grid.ofRows
private theorem box11395_5_gram23_run0_eq : (box11395_5_gram22_left.bind (run row11395Orientation.signs 13 0x32b6b285b375b573b563b372b3627285b2638253b372b3626532)) = box11395_5_gram23_run0 := by decide +kernel

private theorem box11395_5_gram23_run : box11395_5_gram22_left.bind (run row11395Orientation.signs 13 0x32b6b285b375b573b563b372b3627285b2638253b372b3626532) = box11395_5_gram23_run0 :=
  box11395_5_gram23_run0_eq

def box11395_5_gram23 : Tree 12 := .close 13 0x32b6b285b375b573b563b372b3627285b2638253b372b3626532
private theorem box11395_5_gram23_checked : box11395_5_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box11395_5_gram23_run (by decide +kernel)

private def box11395_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram22_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_5_gram24_run0 : Option (Grid 12) := box11395_5_gram24_run0Rows.map Grid.ofRows
private theorem box11395_5_gram24_run0_eq : (box11395_5_gram22_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_5_gram24_run0 := by decide +kernel

private theorem box11395_5_gram24_run : box11395_5_gram22_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_5_gram24_run0 :=
  box11395_5_gram24_run0_eq

def box11395_5_gram24 : Tree 12 := .close 3 0x304140212130
private theorem box11395_5_gram24_checked : box11395_5_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box11395_5_gram24_run (by decide +kernel)

def box11395_5_gram22 : Tree 12 := .split 5 0xb2767653653265727632 2 3 (49203154086259) box11395_5_gram23 box11395_5_gram24
private theorem box11395_5_gram22_checked : box11395_5_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box11395_5_gram22_run box11395_5_gram22_left_eq box11395_5_gram22_right_eq box11395_5_gram23_checked box11395_5_gram24_checked

def box11395_5_gram18 : Tree 12 := .split 5 0x65727632728582538273 3 6 (93160502090557) box11395_5_gram19 box11395_5_gram22
private theorem box11395_5_gram18_checked : box11395_5_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box11395_5_gram18_run box11395_5_gram18_left_eq box11395_5_gram18_right_eq box11395_5_gram19_checked box11395_5_gram22_checked

private def box11395_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_5_gram25_run0 : Option (Grid 12) := box11395_5_gram25_run0Rows.map Grid.ofRows
private theorem box11395_5_gram25_run0_eq : (box11395_5_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_5_gram25_run0 := by decide +kernel

private theorem box11395_5_gram25_run : box11395_5_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_5_gram25_run0 :=
  box11395_5_gram25_run0_eq

def box11395_5_gram25 : Tree 12 := .close 3 0x304140212130
private theorem box11395_5_gram25_checked : box11395_5_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box11395_5_gram25_run (by decide +kernel)

def box11395_5_gram17 : Tree 12 := .split 0 0x0 2 3 (79422753934833) box11395_5_gram18 box11395_5_gram25
private theorem box11395_5_gram17_checked : box11395_5_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box11395_5_gram17_run box11395_5_gram17_left_eq box11395_5_gram17_right_eq box11395_5_gram18_checked box11395_5_gram25_checked

private theorem box11395_5_gram26_run : box11395_5_gram16_right.bind (run row11395Orientation.signs 0 0x0) = box11395_5_gram16_right :=
  run_from_zero row11395Orientation.signs 0 box11395_5_gram16_right

private def box11395_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram16_right 0 0 2 3 (79422753934833) false).map Grid.toRows)
private def box11395_5_gram26_left : Option (Grid 12) := box11395_5_gram26_leftRows.map Grid.ofRows
private theorem box11395_5_gram26_left_eq : splitChild? row11395Orientation.signs box11395_5_gram16_right 0 0 2 3 (79422753934833) false = box11395_5_gram26_left := by decide +kernel

private def box11395_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram16_right 0 0 2 3 (79422753934833) true).map Grid.toRows)
private def box11395_5_gram26_right : Option (Grid 12) := box11395_5_gram26_rightRows.map Grid.ofRows
private theorem box11395_5_gram26_right_eq : splitChild? row11395Orientation.signs box11395_5_gram16_right 0 0 2 3 (79422753934833) true = box11395_5_gram26_right := by decide +kernel

private def box11395_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram26_left.bind (run row11395Orientation.signs 2 0x82538273))).map Grid.toRows)
private def box11395_5_gram27_run0 : Option (Grid 12) := box11395_5_gram27_run0Rows.map Grid.ofRows
private theorem box11395_5_gram27_run0_eq : (box11395_5_gram26_left.bind (run row11395Orientation.signs 2 0x82538273)) = box11395_5_gram27_run0 := by decide +kernel

private theorem box11395_5_gram27_run : box11395_5_gram26_left.bind (run row11395Orientation.signs 2 0x82538273) = box11395_5_gram27_run0 :=
  box11395_5_gram27_run0_eq

private def box11395_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram27_run0 0 0 3 6 (168389833083592) false).map Grid.toRows)
private def box11395_5_gram27_left : Option (Grid 12) := box11395_5_gram27_leftRows.map Grid.ofRows
private theorem box11395_5_gram27_left_eq : splitChild? row11395Orientation.signs box11395_5_gram27_run0 0 0 3 6 (168389833083592) false = box11395_5_gram27_left := by decide +kernel

private def box11395_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram27_run0 0 0 3 6 (168389833083592) true).map Grid.toRows)
private def box11395_5_gram27_right : Option (Grid 12) := box11395_5_gram27_rightRows.map Grid.ofRows
private theorem box11395_5_gram27_right_eq : splitChild? row11395Orientation.signs box11395_5_gram27_run0 0 0 3 6 (168389833083592) true = box11395_5_gram27_right := by decide +kernel

private def box11395_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram27_left.bind (run row11395Orientation.signs 3 0xb27676537632))).map Grid.toRows)
private def box11395_5_gram28_run0 : Option (Grid 12) := box11395_5_gram28_run0Rows.map Grid.ofRows
private theorem box11395_5_gram28_run0_eq : (box11395_5_gram27_left.bind (run row11395Orientation.signs 3 0xb27676537632)) = box11395_5_gram28_run0 := by decide +kernel

private theorem box11395_5_gram28_run : box11395_5_gram27_left.bind (run row11395Orientation.signs 3 0xb27676537632) = box11395_5_gram28_run0 :=
  box11395_5_gram28_run0_eq

private def box11395_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram28_run0 0 0 2 3 (49203154086259) false).map Grid.toRows)
private def box11395_5_gram28_left : Option (Grid 12) := box11395_5_gram28_leftRows.map Grid.ofRows
private theorem box11395_5_gram28_left_eq : splitChild? row11395Orientation.signs box11395_5_gram28_run0 0 0 2 3 (49203154086259) false = box11395_5_gram28_left := by decide +kernel

private def box11395_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_5_gram28_run0 0 0 2 3 (49203154086259) true).map Grid.toRows)
private def box11395_5_gram28_right : Option (Grid 12) := box11395_5_gram28_rightRows.map Grid.ofRows
private theorem box11395_5_gram28_right_eq : splitChild? row11395Orientation.signs box11395_5_gram28_run0 0 0 2 3 (49203154086259) true = box11395_5_gram28_right := by decide +kernel

private def box11395_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram28_left.bind (run row11395Orientation.signs 4 0x32b6b2737253b362))).map Grid.toRows)
private def box11395_5_gram29_run0 : Option (Grid 12) := box11395_5_gram29_run0Rows.map Grid.ofRows
private theorem box11395_5_gram29_run0_eq : (box11395_5_gram28_left.bind (run row11395Orientation.signs 4 0x32b6b2737253b362)) = box11395_5_gram29_run0 := by decide +kernel

private theorem box11395_5_gram29_run : box11395_5_gram28_left.bind (run row11395Orientation.signs 4 0x32b6b2737253b362) = box11395_5_gram29_run0 :=
  box11395_5_gram29_run0_eq

def box11395_5_gram29 : Tree 12 := .close 4 0x32b6b2737253b362
private theorem box11395_5_gram29_checked : box11395_5_gram29.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box11395_5_gram29_run (by decide +kernel)

private def box11395_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram28_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_5_gram30_run0 : Option (Grid 12) := box11395_5_gram30_run0Rows.map Grid.ofRows
private theorem box11395_5_gram30_run0_eq : (box11395_5_gram28_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_5_gram30_run0 := by decide +kernel

private theorem box11395_5_gram30_run : box11395_5_gram28_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_5_gram30_run0 :=
  box11395_5_gram30_run0_eq

def box11395_5_gram30 : Tree 12 := .close 3 0x304140212130
private theorem box11395_5_gram30_checked : box11395_5_gram30.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box11395_5_gram30_run (by decide +kernel)

def box11395_5_gram28 : Tree 12 := .split 3 0xb27676537632 2 3 (49203154086259) box11395_5_gram29 box11395_5_gram30
private theorem box11395_5_gram28_checked : box11395_5_gram28.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box11395_5_gram28_run box11395_5_gram28_left_eq box11395_5_gram28_right_eq box11395_5_gram29_checked box11395_5_gram30_checked

private def box11395_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram27_right.bind (run row11395Orientation.signs 5 0x82656583865365828630))).map Grid.toRows)
private def box11395_5_gram31_run0 : Option (Grid 12) := box11395_5_gram31_run0Rows.map Grid.ofRows
private theorem box11395_5_gram31_run0_eq : (box11395_5_gram27_right.bind (run row11395Orientation.signs 5 0x82656583865365828630)) = box11395_5_gram31_run0 := by decide +kernel

private theorem box11395_5_gram31_run : box11395_5_gram27_right.bind (run row11395Orientation.signs 5 0x82656583865365828630) = box11395_5_gram31_run0 :=
  box11395_5_gram31_run0_eq

def box11395_5_gram31 : Tree 12 := .close 5 0x82656583865365828630
private theorem box11395_5_gram31_checked : box11395_5_gram31.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box11395_5_gram31_run (by decide +kernel)

def box11395_5_gram27 : Tree 12 := .split 2 0x82538273 3 6 (168389833083592) box11395_5_gram28 box11395_5_gram31
private theorem box11395_5_gram27_checked : box11395_5_gram27.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box11395_5_gram27_run box11395_5_gram27_left_eq box11395_5_gram27_right_eq box11395_5_gram28_checked box11395_5_gram31_checked

private def box11395_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_5_gram26_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_5_gram32_run0 : Option (Grid 12) := box11395_5_gram32_run0Rows.map Grid.ofRows
private theorem box11395_5_gram32_run0_eq : (box11395_5_gram26_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_5_gram32_run0 := by decide +kernel

private theorem box11395_5_gram32_run : box11395_5_gram26_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_5_gram32_run0 :=
  box11395_5_gram32_run0_eq

def box11395_5_gram32 : Tree 12 := .close 3 0x304140212130
private theorem box11395_5_gram32_checked : box11395_5_gram32.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box11395_5_gram32_run (by decide +kernel)

def box11395_5_gram26 : Tree 12 := .split 0 0x0 2 3 (79422753934833) box11395_5_gram27 box11395_5_gram32
private theorem box11395_5_gram26_checked : box11395_5_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box11395_5_gram26_run box11395_5_gram26_left_eq box11395_5_gram26_right_eq box11395_5_gram27_checked box11395_5_gram32_checked

def box11395_5_gram16 : Tree 12 := .split 0 0x0 3 6 (130775167587075) box11395_5_gram17 box11395_5_gram26
private theorem box11395_5_gram16_checked : box11395_5_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_5_gram16_run box11395_5_gram16_left_eq box11395_5_gram16_right_eq box11395_5_gram17_checked box11395_5_gram26_checked

def box11395_5_gram0 : Tree 12 := .split 9 0x4031327081434381a1844253814363724381 3 6 (55545836594040) box11395_5_gram1 box11395_5_gram16
private theorem box11395_5_gram0_checked : box11395_5_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_5_start = true :=
  Tree.checkToFrom_split_eq box11395_5_gram0_run box11395_5_gram0_left_eq box11395_5_gram0_right_eq box11395_5_gram1_checked box11395_5_gram16_checked

def box11395_5 : CoherenceTree 12 := .box box11395_5_gram0

theorem box11395_5_checked : box11395_5.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11395_5_gram0)
    box11395_5_start_eq box11395_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
