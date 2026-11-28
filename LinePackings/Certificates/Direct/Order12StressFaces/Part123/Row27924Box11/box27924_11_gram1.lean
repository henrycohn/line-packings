module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.Bounds

/-! # Gram checks for row 27924 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram0_left.bind (run row27924Orientation.signs 9 0x928332105021213032102130321082713271))).map Grid.toRows)
private def box27924_11_gram1_run0 : Option (Grid 12) := box27924_11_gram1_run0Rows.map Grid.ofRows
private theorem box27924_11_gram1_run0_eq : (box27924_11_gram0_left.bind (run row27924Orientation.signs 9 0x928332105021213032102130321082713271)) = box27924_11_gram1_run0 := by decide +kernel

private theorem box27924_11_gram1_run : box27924_11_gram0_left.bind (run row27924Orientation.signs 9 0x928332105021213032102130321082713271) = box27924_11_gram1_run0 :=
  box27924_11_gram1_run0_eq

private def box27924_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram1_run0 0 0 3 7 (78214415462468) false).map Grid.toRows)
private def box27924_11_gram1_left : Option (Grid 12) := box27924_11_gram1_leftRows.map Grid.ofRows
private theorem box27924_11_gram1_left_eq : splitChild? row27924Orientation.signs box27924_11_gram1_run0 0 0 3 7 (78214415462468) false = box27924_11_gram1_left := by decide +kernel

private def box27924_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram1_run0 0 0 3 7 (78214415462468) true).map Grid.toRows)
private def box27924_11_gram1_right : Option (Grid 12) := box27924_11_gram1_rightRows.map Grid.ofRows
private theorem box27924_11_gram1_right_eq : splitChild? row27924Orientation.signs box27924_11_gram1_run0 0 0 3 7 (78214415462468) true = box27924_11_gram1_right := by decide +kernel

private theorem box27924_11_gram2_run : box27924_11_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_11_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_11_gram1_left

private def box27924_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram1_left 0 0 1 7 (-148740496746576) false).map Grid.toRows)
private def box27924_11_gram2_left : Option (Grid 12) := box27924_11_gram2_leftRows.map Grid.ofRows
private theorem box27924_11_gram2_left_eq : splitChild? row27924Orientation.signs box27924_11_gram1_left 0 0 1 7 (-148740496746576) false = box27924_11_gram2_left := by decide +kernel

private def box27924_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram1_left 0 0 1 7 (-148740496746576) true).map Grid.toRows)
private def box27924_11_gram2_right : Option (Grid 12) := box27924_11_gram2_rightRows.map Grid.ofRows
private theorem box27924_11_gram2_right_eq : splitChild? row27924Orientation.signs box27924_11_gram1_left 0 0 1 7 (-148740496746576) true = box27924_11_gram2_right := by decide +kernel

private def box27924_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram2_left.bind (run row27924Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27924_11_gram3_run0 : Option (Grid 12) := box27924_11_gram3_run0Rows.map Grid.ofRows
private theorem box27924_11_gram3_run0_eq : (box27924_11_gram2_left.bind (run row27924Orientation.signs 1 0x3271)) = box27924_11_gram3_run0 := by decide +kernel

private theorem box27924_11_gram3_run : box27924_11_gram2_left.bind (run row27924Orientation.signs 1 0x3271) = box27924_11_gram3_run0 :=
  box27924_11_gram3_run0_eq

def box27924_11_gram3 : Tree 12 := .close 1 0x3271
private theorem box27924_11_gram3_checked : box27924_11_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram3_run (by decide +kernel)

private def box27924_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram2_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_11_gram4_run0 : Option (Grid 12) := box27924_11_gram4_run0Rows.map Grid.ofRows
private theorem box27924_11_gram4_run0_eq : (box27924_11_gram2_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_11_gram4_run0 := by decide +kernel

private theorem box27924_11_gram4_run : box27924_11_gram2_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_11_gram4_run0 :=
  box27924_11_gram4_run0_eq

private def box27924_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram4_run0 0 0 3 7 (51855192933783) false).map Grid.toRows)
private def box27924_11_gram4_left : Option (Grid 12) := box27924_11_gram4_leftRows.map Grid.ofRows
private theorem box27924_11_gram4_left_eq : splitChild? row27924Orientation.signs box27924_11_gram4_run0 0 0 3 7 (51855192933783) false = box27924_11_gram4_left := by decide +kernel

private def box27924_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram4_run0 0 0 3 7 (51855192933783) true).map Grid.toRows)
private def box27924_11_gram4_right : Option (Grid 12) := box27924_11_gram4_rightRows.map Grid.ofRows
private theorem box27924_11_gram4_right_eq : splitChild? row27924Orientation.signs box27924_11_gram4_run0 0 0 3 7 (51855192933783) true = box27924_11_gram4_right := by decide +kernel

private def box27924_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram4_left.bind (run row27924Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27924_11_gram5_run0 : Option (Grid 12) := box27924_11_gram5_run0Rows.map Grid.ofRows
private theorem box27924_11_gram5_run0_eq : (box27924_11_gram4_left.bind (run row27924Orientation.signs 1 0x4350)) = box27924_11_gram5_run0 := by decide +kernel

private theorem box27924_11_gram5_run : box27924_11_gram4_left.bind (run row27924Orientation.signs 1 0x4350) = box27924_11_gram5_run0 :=
  box27924_11_gram5_run0_eq

private def box27924_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram5_run0 0 0 1 7 (-130899258590713) false).map Grid.toRows)
private def box27924_11_gram5_left : Option (Grid 12) := box27924_11_gram5_leftRows.map Grid.ofRows
private theorem box27924_11_gram5_left_eq : splitChild? row27924Orientation.signs box27924_11_gram5_run0 0 0 1 7 (-130899258590713) false = box27924_11_gram5_left := by decide +kernel

private def box27924_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram5_run0 0 0 1 7 (-130899258590713) true).map Grid.toRows)
private def box27924_11_gram5_right : Option (Grid 12) := box27924_11_gram5_rightRows.map Grid.ofRows
private theorem box27924_11_gram5_right_eq : splitChild? row27924Orientation.signs box27924_11_gram5_run0 0 0 1 7 (-130899258590713) true = box27924_11_gram5_right := by decide +kernel

private def box27924_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram5_left.bind (run row27924Orientation.signs 32 0x54616451652164a861a8a18686a565b3a56263526152862161a8a18686a563a5a365a58465b35273a56263526152a281862185215321321065b352738672765263526152532165b352736532532121306320321052736352605250414031532143502130321052734051a5418541504140315321502143502130321021735471437182713271))).map Grid.toRows)
private def box27924_11_gram6_run0 : Option (Grid 12) := box27924_11_gram6_run0Rows.map Grid.ofRows
private theorem box27924_11_gram6_run0_eq : (box27924_11_gram5_left.bind (run row27924Orientation.signs 32 0x54616451652164a861a8a18686a565b3a56263526152862161a8a18686a563a5a365a58465b35273a56263526152a281862185215321321065b352738672765263526152532165b352736532532121306320321052736352605250414031532143502130321052734051a5418541504140315321502143502130321021735471437182713271)) = box27924_11_gram6_run0 := by decide +kernel

private def box27924_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram6_run0.bind (run row27924Orientation.signs 32 0x54616451652164a861a8a18686a565b3a56263526152862161a8a18686a563a5a365a58465b35273a56263526152a281862185215321321065b3527386727652635261525321))).map Grid.toRows)
private def box27924_11_gram6_run32 : Option (Grid 12) := box27924_11_gram6_run32Rows.map Grid.ofRows
private theorem box27924_11_gram6_run32_eq : (box27924_11_gram6_run0.bind (run row27924Orientation.signs 32 0x54616451652164a861a8a18686a565b3a56263526152862161a8a18686a563a5a365a58465b35273a56263526152a281862185215321321065b3527386727652635261525321)) = box27924_11_gram6_run32 := by decide +kernel

private def box27924_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram6_run32.bind (run row27924Orientation.signs 3 0x546164516521))).map Grid.toRows)
private def box27924_11_gram6_run64 : Option (Grid 12) := box27924_11_gram6_run64Rows.map Grid.ofRows
private theorem box27924_11_gram6_run64_eq : (box27924_11_gram6_run32.bind (run row27924Orientation.signs 3 0x546164516521)) = box27924_11_gram6_run64 := by decide +kernel

private theorem box27924_11_gram6_run : box27924_11_gram5_left.bind (run row27924Orientation.signs 67 0x54616451652164a861a8a18686a565b3a56263526152862161a8a18686a563a5a365a58465b35273a56263526152a281862185215321321065b352738672765263526152532165b352736532532121306320321052736352605250414031532143502130321052734051a5418541504140315321502143502130321021735471437182713271) = box27924_11_gram6_run64 :=
  run_from_eq row27924Orientation.signs 32 35 0x54616451652164a861a8a18686a565b3a56263526152862161a8a18686a563a5a365a58465b35273a56263526152a281862185215321321065b352738672765263526152532165b352736532532121306320321052736352605250414031532143502130321052734051a5418541504140315321502143502130321021735471437182713271 box27924_11_gram6_run0_eq (run_from_eq row27924Orientation.signs 32 3 0x54616451652164a861a8a18686a565b3a56263526152862161a8a18686a563a5a365a58465b35273a56263526152a281862185215321321065b3527386727652635261525321 box27924_11_gram6_run32_eq (box27924_11_gram6_run64_eq))

def box27924_11_gram6 : Tree 12 := .close 67 0x54616451652164a861a8a18686a565b3a56263526152862161a8a18686a563a5a365a58465b35273a56263526152a281862185215321321065b352738672765263526152532165b352736532532121306320321052736352605250414031532143502130321052734051a5418541504140315321502143502130321021735471437182713271
private theorem box27924_11_gram6_checked : box27924_11_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram6_run (by decide +kernel)

private def box27924_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram5_right.bind (run row27924Orientation.signs 7 0x9153a5415341a041403154714371))).map Grid.toRows)
private def box27924_11_gram7_run0 : Option (Grid 12) := box27924_11_gram7_run0Rows.map Grid.ofRows
private theorem box27924_11_gram7_run0_eq : (box27924_11_gram5_right.bind (run row27924Orientation.signs 7 0x9153a5415341a041403154714371)) = box27924_11_gram7_run0 := by decide +kernel

private theorem box27924_11_gram7_run : box27924_11_gram5_right.bind (run row27924Orientation.signs 7 0x9153a5415341a041403154714371) = box27924_11_gram7_run0 :=
  box27924_11_gram7_run0_eq

private def box27924_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram7_run0 0 0 3 7 (38675581669440) false).map Grid.toRows)
private def box27924_11_gram7_left : Option (Grid 12) := box27924_11_gram7_leftRows.map Grid.ofRows
private theorem box27924_11_gram7_left_eq : splitChild? row27924Orientation.signs box27924_11_gram7_run0 0 0 3 7 (38675581669440) false = box27924_11_gram7_left := by decide +kernel

private def box27924_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram7_run0 0 0 3 7 (38675581669440) true).map Grid.toRows)
private def box27924_11_gram7_right : Option (Grid 12) := box27924_11_gram7_rightRows.map Grid.ofRows
private theorem box27924_11_gram7_right_eq : splitChild? row27924Orientation.signs box27924_11_gram7_run0 0 0 3 7 (38675581669440) true = box27924_11_gram7_right := by decide +kernel

private def box27924_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram7_left.bind (run row27924Orientation.signs 12 0xb397b753b397b753b397b753534191b7b1759783b7534371))).map Grid.toRows)
private def box27924_11_gram8_run0 : Option (Grid 12) := box27924_11_gram8_run0Rows.map Grid.ofRows
private theorem box27924_11_gram8_run0_eq : (box27924_11_gram7_left.bind (run row27924Orientation.signs 12 0xb397b753b397b753b397b753534191b7b1759783b7534371)) = box27924_11_gram8_run0 := by decide +kernel

private theorem box27924_11_gram8_run : box27924_11_gram7_left.bind (run row27924Orientation.signs 12 0xb397b753b397b753b397b753534191b7b1759783b7534371) = box27924_11_gram8_run0 :=
  box27924_11_gram8_run0_eq

private def box27924_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram8_run0 0 0 1 7 (-121978639512781) false).map Grid.toRows)
private def box27924_11_gram8_left : Option (Grid 12) := box27924_11_gram8_leftRows.map Grid.ofRows
private theorem box27924_11_gram8_left_eq : splitChild? row27924Orientation.signs box27924_11_gram8_run0 0 0 1 7 (-121978639512781) false = box27924_11_gram8_left := by decide +kernel

private def box27924_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram8_run0 0 0 1 7 (-121978639512781) true).map Grid.toRows)
private def box27924_11_gram8_right : Option (Grid 12) := box27924_11_gram8_rightRows.map Grid.ofRows
private theorem box27924_11_gram8_right_eq : splitChild? row27924Orientation.signs box27924_11_gram8_run0 0 0 1 7 (-121978639512781) true = box27924_11_gram8_right := by decide +kernel

private def box27924_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram8_left.bind (run row27924Orientation.signs 32 0x21a9a2b6a174a793b2739273ba53a592a392a192ba62a35292a1a28121303210a5b9a2b6ba84b873b27392735273b753b453ba4321303210b397b4754375a58495738573b753854153412130a3849173547143713271))).map Grid.toRows)
private def box27924_11_gram9_run0 : Option (Grid 12) := box27924_11_gram9_run0Rows.map Grid.ofRows
private theorem box27924_11_gram9_run0_eq : (box27924_11_gram8_left.bind (run row27924Orientation.signs 32 0x21a9a2b6a174a793b2739273ba53a592a392a192ba62a35292a1a28121303210a5b9a2b6ba84b873b27392735273b753b453ba4321303210b397b4754375a58495738573b753854153412130a3849173547143713271)) = box27924_11_gram9_run0 := by decide +kernel

private def box27924_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram9_run0.bind (run row27924Orientation.signs 11 0x21a9a2b6a174a793b2739273ba53a592a392a192ba62))).map Grid.toRows)
private def box27924_11_gram9_run32 : Option (Grid 12) := box27924_11_gram9_run32Rows.map Grid.ofRows
private theorem box27924_11_gram9_run32_eq : (box27924_11_gram9_run0.bind (run row27924Orientation.signs 11 0x21a9a2b6a174a793b2739273ba53a592a392a192ba62)) = box27924_11_gram9_run32 := by decide +kernel

private theorem box27924_11_gram9_run : box27924_11_gram8_left.bind (run row27924Orientation.signs 43 0x21a9a2b6a174a793b2739273ba53a592a392a192ba62a35292a1a28121303210a5b9a2b6ba84b873b27392735273b753b453ba4321303210b397b4754375a58495738573b753854153412130a3849173547143713271) = box27924_11_gram9_run32 :=
  run_from_eq row27924Orientation.signs 32 11 0x21a9a2b6a174a793b2739273ba53a592a392a192ba62a35292a1a28121303210a5b9a2b6ba84b873b27392735273b753b453ba4321303210b397b4754375a58495738573b753854153412130a3849173547143713271 box27924_11_gram9_run0_eq (box27924_11_gram9_run32_eq)

def box27924_11_gram9 : Tree 12 := .close 43 0x21a9a2b6a174a793b2739273ba53a592a392a192ba62a35292a1a28121303210a5b9a2b6ba84b873b27392735273b753b453ba4321303210b397b4754375a58495738573b753854153412130a3849173547143713271
private theorem box27924_11_gram9_checked : box27924_11_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram9_run (by decide +kernel)

private def box27924_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram8_right.bind (run row27924Orientation.signs 32 0x521021a9a2b6a174a793b273ba53b753a543a592a35292a1a2815341504140312130a5b9b397a2b64375ba84b8739573b27392735273b753b453ba4353413270b4759173547143717031))).map Grid.toRows)
private def box27924_11_gram10_run0 : Option (Grid 12) := box27924_11_gram10_run0Rows.map Grid.ofRows
private theorem box27924_11_gram10_run0_eq : (box27924_11_gram8_right.bind (run row27924Orientation.signs 32 0x521021a9a2b6a174a793b273ba53b753a543a592a35292a1a2815341504140312130a5b9b397a2b64375ba84b8739573b27392735273b753b453ba4353413270b4759173547143717031)) = box27924_11_gram10_run0 := by decide +kernel

private def box27924_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram10_run0.bind (run row27924Orientation.signs 5 0x521021a9a2b6a174a793))).map Grid.toRows)
private def box27924_11_gram10_run32 : Option (Grid 12) := box27924_11_gram10_run32Rows.map Grid.ofRows
private theorem box27924_11_gram10_run32_eq : (box27924_11_gram10_run0.bind (run row27924Orientation.signs 5 0x521021a9a2b6a174a793)) = box27924_11_gram10_run32 := by decide +kernel

private theorem box27924_11_gram10_run : box27924_11_gram8_right.bind (run row27924Orientation.signs 37 0x521021a9a2b6a174a793b273ba53b753a543a592a35292a1a2815341504140312130a5b9b397a2b64375ba84b8739573b27392735273b753b453ba4353413270b4759173547143717031) = box27924_11_gram10_run32 :=
  run_from_eq row27924Orientation.signs 32 5 0x521021a9a2b6a174a793b273ba53b753a543a592a35292a1a2815341504140312130a5b9b397a2b64375ba84b8739573b27392735273b753b453ba4353413270b4759173547143717031 box27924_11_gram10_run0_eq (box27924_11_gram10_run32_eq)

def box27924_11_gram10 : Tree 12 := .close 37 0x521021a9a2b6a174a793b273ba53b753a543a592a35292a1a2815341504140312130a5b9b397a2b64375ba84b8739573b27392735273b753b453ba4353413270b4759173547143717031
private theorem box27924_11_gram10_checked : box27924_11_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram10_run (by decide +kernel)

def box27924_11_gram8 : Tree 12 := .split 12 0xb397b753b397b753b397b753534191b7b1759783b7534371 1 7 (-121978639512781) box27924_11_gram9 box27924_11_gram10
private theorem box27924_11_gram8_checked : box27924_11_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram8_run box27924_11_gram8_left_eq box27924_11_gram8_right_eq box27924_11_gram9_checked box27924_11_gram10_checked

private def box27924_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram7_right.bind (run row27924Orientation.signs 32 0x21a992a6a265a584a574a17465b3a793a352635296213210a2b665b3b2735273b753a56263526152a281ba9021303210b397a08465b3927382735273b0738073b7532130632032108597b39791739073b753705365b2635260524031502121303210b39797838573b273527321735073b753b253437132717031))).map Grid.toRows)
private def box27924_11_gram11_run0 : Option (Grid 12) := box27924_11_gram11_run0Rows.map Grid.ofRows
private theorem box27924_11_gram11_run0_eq : (box27924_11_gram7_right.bind (run row27924Orientation.signs 32 0x21a992a6a265a584a574a17465b3a793a352635296213210a2b665b3b2735273b753a56263526152a281ba9021303210b397a08465b3927382735273b0738073b7532130632032108597b39791739073b753705365b2635260524031502121303210b39797838573b273527321735073b753b253437132717031)) = box27924_11_gram11_run0 := by decide +kernel

private def box27924_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram11_run0.bind (run row27924Orientation.signs 29 0x21a992a6a265a584a574a17465b3a793a352635296213210a2b665b3b2735273b753a56263526152a281ba9021303210b397a08465b392738273))).map Grid.toRows)
private def box27924_11_gram11_run32 : Option (Grid 12) := box27924_11_gram11_run32Rows.map Grid.ofRows
private theorem box27924_11_gram11_run32_eq : (box27924_11_gram11_run0.bind (run row27924Orientation.signs 29 0x21a992a6a265a584a574a17465b3a793a352635296213210a2b665b3b2735273b753a56263526152a281ba9021303210b397a08465b392738273)) = box27924_11_gram11_run32 := by decide +kernel

private theorem box27924_11_gram11_run : box27924_11_gram7_right.bind (run row27924Orientation.signs 61 0x21a992a6a265a584a574a17465b3a793a352635296213210a2b665b3b2735273b753a56263526152a281ba9021303210b397a08465b3927382735273b0738073b7532130632032108597b39791739073b753705365b2635260524031502121303210b39797838573b273527321735073b753b253437132717031) = box27924_11_gram11_run32 :=
  run_from_eq row27924Orientation.signs 32 29 0x21a992a6a265a584a574a17465b3a793a352635296213210a2b665b3b2735273b753a56263526152a281ba9021303210b397a08465b3927382735273b0738073b7532130632032108597b39791739073b753705365b2635260524031502121303210b39797838573b273527321735073b753b253437132717031 box27924_11_gram11_run0_eq (box27924_11_gram11_run32_eq)

def box27924_11_gram11 : Tree 12 := .close 61 0x21a992a6a265a584a574a17465b3a793a352635296213210a2b665b3b2735273b753a56263526152a281ba9021303210b397a08465b3927382735273b0738073b7532130632032108597b39791739073b753705365b2635260524031502121303210b39797838573b273527321735073b753b253437132717031
private theorem box27924_11_gram11_checked : box27924_11_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram11_run (by decide +kernel)

def box27924_11_gram7 : Tree 12 := .split 7 0x9153a5415341a041403154714371 3 7 (38675581669440) box27924_11_gram8 box27924_11_gram11
private theorem box27924_11_gram7_checked : box27924_11_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram7_run box27924_11_gram7_left_eq box27924_11_gram7_right_eq box27924_11_gram8_checked box27924_11_gram11_checked

def box27924_11_gram5 : Tree 12 := .split 1 0x4350 1 7 (-130899258590713) box27924_11_gram6 box27924_11_gram7
private theorem box27924_11_gram5_checked : box27924_11_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram5_run box27924_11_gram5_left_eq box27924_11_gram5_right_eq box27924_11_gram6_checked box27924_11_gram7_checked

private def box27924_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram4_right.bind (run row27924Orientation.signs 32 0xa174a154a793a562a162a3526152a541a2b665b3b253a562a162635261525321ba90321061a8b0975287a08465b3857390738073b75365b26352a281547185417031403186215321435021306320612032105287a1848573b2738273b753b25386726152605285328132713254714371b05153215021213032108273527350737132803270325321a021213032108273a2812130321076b9b17597832173b75332717031))).map Grid.toRows)
private def box27924_11_gram12_run0 : Option (Grid 12) := box27924_11_gram12_run0Rows.map Grid.ofRows
private theorem box27924_11_gram12_run0_eq : (box27924_11_gram4_right.bind (run row27924Orientation.signs 32 0xa174a154a793a562a162a3526152a541a2b665b3b253a562a162635261525321ba90321061a8b0975287a08465b3857390738073b75365b26352a281547185417031403186215321435021306320612032105287a1848573b2738273b753b25386726152605285328132713254714371b05153215021213032108273527350737132803270325321a021213032108273a2812130321076b9b17597832173b75332717031)) = box27924_11_gram12_run0 := by decide +kernel

private def box27924_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram12_run0.bind (run row27924Orientation.signs 32 0xa174a154a793a562a162a3526152a541a2b665b3b253a562a162635261525321ba90321061a8b0975287a08465b3857390738073b75365b26352a281547185417031403186215321435021306320612032105287a1848573b2738273b753b25386726152))).map Grid.toRows)
private def box27924_11_gram12_run32 : Option (Grid 12) := box27924_11_gram12_run32Rows.map Grid.ofRows
private theorem box27924_11_gram12_run32_eq : (box27924_11_gram12_run0.bind (run row27924Orientation.signs 32 0xa174a154a793a562a162a3526152a541a2b665b3b253a562a162635261525321ba90321061a8b0975287a08465b3857390738073b75365b26352a281547185417031403186215321435021306320612032105287a1848573b2738273b753b25386726152)) = box27924_11_gram12_run32 := by decide +kernel

private def box27924_11_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram12_run32.bind (run row27924Orientation.signs 18 0xa174a154a793a562a162a3526152a541a2b665b3b253a562a162635261525321ba903210))).map Grid.toRows)
private def box27924_11_gram12_run64 : Option (Grid 12) := box27924_11_gram12_run64Rows.map Grid.ofRows
private theorem box27924_11_gram12_run64_eq : (box27924_11_gram12_run32.bind (run row27924Orientation.signs 18 0xa174a154a793a562a162a3526152a541a2b665b3b253a562a162635261525321ba903210)) = box27924_11_gram12_run64 := by decide +kernel

private theorem box27924_11_gram12_run : box27924_11_gram4_right.bind (run row27924Orientation.signs 82 0xa174a154a793a562a162a3526152a541a2b665b3b253a562a162635261525321ba90321061a8b0975287a08465b3857390738073b75365b26352a281547185417031403186215321435021306320612032105287a1848573b2738273b753b25386726152605285328132713254714371b05153215021213032108273527350737132803270325321a021213032108273a2812130321076b9b17597832173b75332717031) = box27924_11_gram12_run64 :=
  run_from_eq row27924Orientation.signs 32 50 0xa174a154a793a562a162a3526152a541a2b665b3b253a562a162635261525321ba90321061a8b0975287a08465b3857390738073b75365b26352a281547185417031403186215321435021306320612032105287a1848573b2738273b753b25386726152605285328132713254714371b05153215021213032108273527350737132803270325321a021213032108273a2812130321076b9b17597832173b75332717031 box27924_11_gram12_run0_eq (run_from_eq row27924Orientation.signs 32 18 0xa174a154a793a562a162a3526152a541a2b665b3b253a562a162635261525321ba90321061a8b0975287a08465b3857390738073b75365b26352a281547185417031403186215321435021306320612032105287a1848573b2738273b753b25386726152 box27924_11_gram12_run32_eq (box27924_11_gram12_run64_eq))

def box27924_11_gram12 : Tree 12 := .close 82 0xa174a154a793a562a162a3526152a541a2b665b3b253a562a162635261525321ba90321061a8b0975287a08465b3857390738073b75365b26352a281547185417031403186215321435021306320612032105287a1848573b2738273b753b25386726152605285328132713254714371b05153215021213032108273527350737132803270325321a021213032108273a2812130321076b9b17597832173b75332717031
private theorem box27924_11_gram12_checked : box27924_11_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram12_run (by decide +kernel)

def box27924_11_gram4 : Tree 12 := .split 1 0x5471 3 7 (51855192933783) box27924_11_gram5 box27924_11_gram12
private theorem box27924_11_gram4_checked : box27924_11_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram4_run box27924_11_gram4_left_eq box27924_11_gram4_right_eq box27924_11_gram5_checked box27924_11_gram12_checked

def box27924_11_gram2 : Tree 12 := .split 0 0x0 1 7 (-148740496746576) box27924_11_gram3 box27924_11_gram4
private theorem box27924_11_gram2_checked : box27924_11_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram2_run box27924_11_gram2_left_eq box27924_11_gram2_right_eq box27924_11_gram3_checked box27924_11_gram4_checked

private def box27924_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram1_right.bind (run row27924Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27924_11_gram13_run0 : Option (Grid 12) := box27924_11_gram13_run0Rows.map Grid.ofRows
private theorem box27924_11_gram13_run0_eq : (box27924_11_gram1_right.bind (run row27924Orientation.signs 1 0x3271)) = box27924_11_gram13_run0 := by decide +kernel

private theorem box27924_11_gram13_run : box27924_11_gram1_right.bind (run row27924Orientation.signs 1 0x3271) = box27924_11_gram13_run0 :=
  box27924_11_gram13_run0_eq

def box27924_11_gram13 : Tree 12 := .close 1 0x3271
private theorem box27924_11_gram13_checked : box27924_11_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram13_run (by decide +kernel)

def box27924_11_gram1 : Tree 12 := .split 9 0x928332105021213032102130321082713271 3 7 (78214415462468) box27924_11_gram2 box27924_11_gram13
theorem box27924_11_gram1_checked : box27924_11_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram1_run box27924_11_gram1_left_eq box27924_11_gram1_right_eq box27924_11_gram2_checked box27924_11_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
