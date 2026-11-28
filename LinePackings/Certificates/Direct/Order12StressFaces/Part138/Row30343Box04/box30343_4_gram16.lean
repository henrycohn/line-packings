module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box04.Bounds

/-! # Gram checks for row 30343 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_4_gram16_run : box30343_4_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_4_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_4_gram0_right

private def box30343_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram0_right 0 0 1 7 (-12569361524594) false).map Grid.toRows)
private def box30343_4_gram16_left : Option (Grid 12) := box30343_4_gram16_leftRows.map Grid.ofRows
private theorem box30343_4_gram16_left_eq : splitChild? row30343Orientation.signs box30343_4_gram0_right 0 0 1 7 (-12569361524594) false = box30343_4_gram16_left := by decide +kernel

private def box30343_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram0_right 0 0 1 7 (-12569361524594) true).map Grid.toRows)
private def box30343_4_gram16_right : Option (Grid 12) := box30343_4_gram16_rightRows.map Grid.ofRows
private theorem box30343_4_gram16_right_eq : splitChild? row30343Orientation.signs box30343_4_gram0_right 0 0 1 7 (-12569361524594) true = box30343_4_gram16_right := by decide +kernel

private theorem box30343_4_gram17_run : box30343_4_gram16_left.bind (run row30343Orientation.signs 0 0x0) = box30343_4_gram16_left :=
  run_from_zero row30343Orientation.signs 0 box30343_4_gram16_left

private def box30343_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram16_left 0 0 4 7 (-70332766039555) false).map Grid.toRows)
private def box30343_4_gram17_left : Option (Grid 12) := box30343_4_gram17_leftRows.map Grid.ofRows
private theorem box30343_4_gram17_left_eq : splitChild? row30343Orientation.signs box30343_4_gram16_left 0 0 4 7 (-70332766039555) false = box30343_4_gram17_left := by decide +kernel

private def box30343_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram16_left 0 0 4 7 (-70332766039555) true).map Grid.toRows)
private def box30343_4_gram17_right : Option (Grid 12) := box30343_4_gram17_rightRows.map Grid.ofRows
private theorem box30343_4_gram17_right_eq : splitChild? row30343Orientation.signs box30343_4_gram16_left 0 0 4 7 (-70332766039555) true = box30343_4_gram17_right := by decide +kernel

private def box30343_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram17_left.bind (run row30343Orientation.signs 32 0x219792a672b5a28582a472934293927382737263b24363203210639772b52193b243321021934251321043b876a831972197b38792a642a6a296a9b497b487b4a5b475b49184ba7454b17251213074ba63b875b481b476a4b694ba74b17474ba64a964a83197b387a9b497b487b4a89487949184ba7474baa9b497b4ba74a97174ba81b481a4ba74b174a174))).map Grid.toRows)
private def box30343_4_gram18_run0 : Option (Grid 12) := box30343_4_gram18_run0Rows.map Grid.ofRows
private theorem box30343_4_gram18_run0_eq : (box30343_4_gram17_left.bind (run row30343Orientation.signs 32 0x219792a672b5a28582a472934293927382737263b24363203210639772b52193b243321021934251321043b876a831972197b38792a642a6a296a9b497b487b4a5b475b49184ba7454b17251213074ba63b875b481b476a4b694ba74b17474ba64a964a83197b387a9b497b487b4a89487949184ba7474baa9b497b4ba74a97174ba81b481a4ba74b174a174)) = box30343_4_gram18_run0 := by decide +kernel

private def box30343_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram18_run0.bind (run row30343Orientation.signs 32 0x219792a672b5a28582a472934293927382737263b24363203210639772b52193b243321021934251321043b876a831972197b38792a642a6a296a9b497b487b4a5b475b49184ba7454b17251))).map Grid.toRows)
private def box30343_4_gram18_run32 : Option (Grid 12) := box30343_4_gram18_run32Rows.map Grid.ofRows
private theorem box30343_4_gram18_run32_eq : (box30343_4_gram18_run0.bind (run row30343Orientation.signs 32 0x219792a672b5a28582a472934293927382737263b24363203210639772b52193b243321021934251321043b876a831972197b38792a642a6a296a9b497b487b4a5b475b49184ba7454b17251)) = box30343_4_gram18_run32 := by decide +kernel

private def box30343_4_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram18_run32.bind (run row30343Orientation.signs 6 0x219792a672b5a28582a47293))).map Grid.toRows)
private def box30343_4_gram18_run64 : Option (Grid 12) := box30343_4_gram18_run64Rows.map Grid.ofRows
private theorem box30343_4_gram18_run64_eq : (box30343_4_gram18_run32.bind (run row30343Orientation.signs 6 0x219792a672b5a28582a47293)) = box30343_4_gram18_run64 := by decide +kernel

private theorem box30343_4_gram18_run : box30343_4_gram17_left.bind (run row30343Orientation.signs 70 0x219792a672b5a28582a472934293927382737263b24363203210639772b52193b243321021934251321043b876a831972197b38792a642a6a296a9b497b487b4a5b475b49184ba7454b17251213074ba63b875b481b476a4b694ba74b17474ba64a964a83197b387a9b497b487b4a89487949184ba7474baa9b497b4ba74a97174ba81b481a4ba74b174a174) = box30343_4_gram18_run64 :=
  run_from_eq row30343Orientation.signs 32 38 0x219792a672b5a28582a472934293927382737263b24363203210639772b52193b243321021934251321043b876a831972197b38792a642a6a296a9b497b487b4a5b475b49184ba7454b17251213074ba63b875b481b476a4b694ba74b17474ba64a964a83197b387a9b497b487b4a89487949184ba7474baa9b497b4ba74a97174ba81b481a4ba74b174a174 box30343_4_gram18_run0_eq (run_from_eq row30343Orientation.signs 32 6 0x219792a672b5a28582a472934293927382737263b24363203210639772b52193b243321021934251321043b876a831972197b38792a642a6a296a9b497b487b4a5b475b49184ba7454b17251 box30343_4_gram18_run32_eq (box30343_4_gram18_run64_eq))

def box30343_4_gram18 : Tree 12 := .close 70 0x219792a672b5a28582a472934293927382737263b24363203210639772b52193b243321021934251321043b876a831972197b38792a642a6a296a9b497b487b4a5b475b49184ba7454b17251213074ba63b875b481b476a4b694ba74b17474ba64a964a83197b387a9b497b487b4a89487949184ba7474baa9b497b4ba74a97174ba81b481a4ba74b174a174
private theorem box30343_4_gram18_checked : box30343_4_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box30343_4_gram18_run (by decide +kernel)

private def box30343_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram17_right.bind (run row30343Orientation.signs 2 0x87b48794))).map Grid.toRows)
private def box30343_4_gram19_run0 : Option (Grid 12) := box30343_4_gram19_run0Rows.map Grid.ofRows
private theorem box30343_4_gram19_run0_eq : (box30343_4_gram17_right.bind (run row30343Orientation.signs 2 0x87b48794)) = box30343_4_gram19_run0 := by decide +kernel

private theorem box30343_4_gram19_run : box30343_4_gram17_right.bind (run row30343Orientation.signs 2 0x87b48794) = box30343_4_gram19_run0 :=
  box30343_4_gram19_run0_eq

private def box30343_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram19_run0 0 0 1 7 (-42912833282970) false).map Grid.toRows)
private def box30343_4_gram19_left : Option (Grid 12) := box30343_4_gram19_leftRows.map Grid.ofRows
private theorem box30343_4_gram19_left_eq : splitChild? row30343Orientation.signs box30343_4_gram19_run0 0 0 1 7 (-42912833282970) false = box30343_4_gram19_left := by decide +kernel

private def box30343_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram19_run0 0 0 1 7 (-42912833282970) true).map Grid.toRows)
private def box30343_4_gram19_right : Option (Grid 12) := box30343_4_gram19_rightRows.map Grid.ofRows
private theorem box30343_4_gram19_right_eq : splitChild? row30343Orientation.signs box30343_4_gram19_run0 0 0 1 7 (-42912833282970) true = box30343_4_gram19_right := by decide +kernel

private def box30343_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram19_left.bind (run row30343Orientation.signs 14 0x75b4547175b45471817575b4547175b4547175b4547175b4547175b4))).map Grid.toRows)
private def box30343_4_gram20_run0 : Option (Grid 12) := box30343_4_gram20_run0Rows.map Grid.ofRows
private theorem box30343_4_gram20_run0_eq : (box30343_4_gram19_left.bind (run row30343Orientation.signs 14 0x75b4547175b45471817575b4547175b4547175b4547175b4547175b4)) = box30343_4_gram20_run0 := by decide +kernel

private theorem box30343_4_gram20_run : box30343_4_gram19_left.bind (run row30343Orientation.signs 14 0x75b4547175b45471817575b4547175b4547175b4547175b4547175b4) = box30343_4_gram20_run0 :=
  box30343_4_gram20_run0_eq

private def box30343_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram20_run0 0 0 4 7 (-44118852983733) false).map Grid.toRows)
private def box30343_4_gram20_left : Option (Grid 12) := box30343_4_gram20_leftRows.map Grid.ofRows
private theorem box30343_4_gram20_left_eq : splitChild? row30343Orientation.signs box30343_4_gram20_run0 0 0 4 7 (-44118852983733) false = box30343_4_gram20_left := by decide +kernel

private def box30343_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram20_run0 0 0 4 7 (-44118852983733) true).map Grid.toRows)
private def box30343_4_gram20_right : Option (Grid 12) := box30343_4_gram20_rightRows.map Grid.ofRows
private theorem box30343_4_gram20_right_eq : splitChild? row30343Orientation.signs box30343_4_gram20_run0 0 0 4 7 (-44118852983733) true = box30343_4_gram20_right := by decide +kernel

private def box30343_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram20_left.bind (run row30343Orientation.signs 25 0x70547093408380739062506260525471705190415041403193b843b865a8b3973197b387a586a8b497b487b4a5b4ba749174))).map Grid.toRows)
private def box30343_4_gram21_run0 : Option (Grid 12) := box30343_4_gram21_run0Rows.map Grid.ofRows
private theorem box30343_4_gram21_run0_eq : (box30343_4_gram20_left.bind (run row30343Orientation.signs 25 0x70547093408380739062506260525471705190415041403193b843b865a8b3973197b387a586a8b497b487b4a5b4ba749174)) = box30343_4_gram21_run0 := by decide +kernel

private theorem box30343_4_gram21_run : box30343_4_gram20_left.bind (run row30343Orientation.signs 25 0x70547093408380739062506260525471705190415041403193b843b865a8b3973197b387a586a8b497b487b4a5b4ba749174) = box30343_4_gram21_run0 :=
  box30343_4_gram21_run0_eq

def box30343_4_gram21 : Tree 12 := .close 25 0x70547093408380739062506260525471705190415041403193b843b865a8b3973197b387a586a8b497b487b4a5b4ba749174
private theorem box30343_4_gram21_checked : box30343_4_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box30343_4_gram21_run (by decide +kernel)

private def box30343_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram20_right.bind (run row30343Orientation.signs 18 0x70838073807170515041403143b8b3974397319797b487b475b491b481b4b174b1545471))).map Grid.toRows)
private def box30343_4_gram22_run0 : Option (Grid 12) := box30343_4_gram22_run0Rows.map Grid.ofRows
private theorem box30343_4_gram22_run0_eq : (box30343_4_gram20_right.bind (run row30343Orientation.signs 18 0x70838073807170515041403143b8b3974397319797b487b475b491b481b4b174b1545471)) = box30343_4_gram22_run0 := by decide +kernel

private theorem box30343_4_gram22_run : box30343_4_gram20_right.bind (run row30343Orientation.signs 18 0x70838073807170515041403143b8b3974397319797b487b475b491b481b4b174b1545471) = box30343_4_gram22_run0 :=
  box30343_4_gram22_run0_eq

def box30343_4_gram22 : Tree 12 := .close 18 0x70838073807170515041403143b8b3974397319797b487b475b491b481b4b174b1545471
private theorem box30343_4_gram22_checked : box30343_4_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box30343_4_gram22_run (by decide +kernel)

def box30343_4_gram20 : Tree 12 := .split 14 0x75b4547175b45471817575b4547175b4547175b4547175b4547175b4 4 7 (-44118852983733) box30343_4_gram21 box30343_4_gram22
private theorem box30343_4_gram20_checked : box30343_4_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box30343_4_gram20_run box30343_4_gram20_left_eq box30343_4_gram20_right_eq box30343_4_gram21_checked box30343_4_gram22_checked

private def box30343_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram19_right.bind (run row30343Orientation.signs 3 0x75b454b1b174))).map Grid.toRows)
private def box30343_4_gram23_run0 : Option (Grid 12) := box30343_4_gram23_run0Rows.map Grid.ofRows
private theorem box30343_4_gram23_run0_eq : (box30343_4_gram19_right.bind (run row30343Orientation.signs 3 0x75b454b1b174)) = box30343_4_gram23_run0 := by decide +kernel

private theorem box30343_4_gram23_run : box30343_4_gram19_right.bind (run row30343Orientation.signs 3 0x75b454b1b174) = box30343_4_gram23_run0 :=
  box30343_4_gram23_run0_eq

private def box30343_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram23_run0 0 0 4 7 (-44118852983733) false).map Grid.toRows)
private def box30343_4_gram23_left : Option (Grid 12) := box30343_4_gram23_leftRows.map Grid.ofRows
private theorem box30343_4_gram23_left_eq : splitChild? row30343Orientation.signs box30343_4_gram23_run0 0 0 4 7 (-44118852983733) false = box30343_4_gram23_left := by decide +kernel

private def box30343_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram23_run0 0 0 4 7 (-44118852983733) true).map Grid.toRows)
private def box30343_4_gram23_right : Option (Grid 12) := box30343_4_gram23_rightRows.map Grid.ofRows
private theorem box30343_4_gram23_right_eq : splitChild? row30343Orientation.signs box30343_4_gram23_run0 0 0 4 7 (-44118852983733) true = box30343_4_gram23_right := by decide +kernel

private def box30343_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram23_left.bind (run row30343Orientation.signs 32 0x703272a1a29172913291725192312130321021a9319792a6a296a9b491847083a971927172512130321093b83197b38797b487b475b481b481a4ba74b174a174))).map Grid.toRows)
private def box30343_4_gram24_run0 : Option (Grid 12) := box30343_4_gram24_run0Rows.map Grid.ofRows
private theorem box30343_4_gram24_run0_eq : (box30343_4_gram23_left.bind (run row30343Orientation.signs 32 0x703272a1a29172913291725192312130321021a9319792a6a296a9b491847083a971927172512130321093b83197b38797b487b475b481b481a4ba74b174a174)) = box30343_4_gram24_run0 := by decide +kernel

private theorem box30343_4_gram24_run : box30343_4_gram23_left.bind (run row30343Orientation.signs 32 0x703272a1a29172913291725192312130321021a9319792a6a296a9b491847083a971927172512130321093b83197b38797b487b475b481b481a4ba74b174a174) = box30343_4_gram24_run0 :=
  box30343_4_gram24_run0_eq

def box30343_4_gram24 : Tree 12 := .close 32 0x703272a1a29172913291725192312130321021a9319792a6a296a9b491847083a971927172512130321093b83197b38797b487b475b481b481a4ba74b174a174
private theorem box30343_4_gram24_checked : box30343_4_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box30343_4_gram24_run (by decide +kernel)

private def box30343_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram23_right.bind (run row30343Orientation.signs 25 0xb084b054408380735471705175b450b47083b0435471b051b0415041403143b8b3973197b38797b487b475b4b17491745471))).map Grid.toRows)
private def box30343_4_gram25_run0 : Option (Grid 12) := box30343_4_gram25_run0Rows.map Grid.ofRows
private theorem box30343_4_gram25_run0_eq : (box30343_4_gram23_right.bind (run row30343Orientation.signs 25 0xb084b054408380735471705175b450b47083b0435471b051b0415041403143b8b3973197b38797b487b475b4b17491745471)) = box30343_4_gram25_run0 := by decide +kernel

private theorem box30343_4_gram25_run : box30343_4_gram23_right.bind (run row30343Orientation.signs 25 0xb084b054408380735471705175b450b47083b0435471b051b0415041403143b8b3973197b38797b487b475b4b17491745471) = box30343_4_gram25_run0 :=
  box30343_4_gram25_run0_eq

def box30343_4_gram25 : Tree 12 := .close 25 0xb084b054408380735471705175b450b47083b0435471b051b0415041403143b8b3973197b38797b487b475b4b17491745471
private theorem box30343_4_gram25_checked : box30343_4_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box30343_4_gram25_run (by decide +kernel)

def box30343_4_gram23 : Tree 12 := .split 3 0x75b454b1b174 4 7 (-44118852983733) box30343_4_gram24 box30343_4_gram25
private theorem box30343_4_gram23_checked : box30343_4_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box30343_4_gram23_run box30343_4_gram23_left_eq box30343_4_gram23_right_eq box30343_4_gram24_checked box30343_4_gram25_checked

def box30343_4_gram19 : Tree 12 := .split 2 0x87b48794 1 7 (-42912833282970) box30343_4_gram20 box30343_4_gram23
private theorem box30343_4_gram19_checked : box30343_4_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box30343_4_gram19_run box30343_4_gram19_left_eq box30343_4_gram19_right_eq box30343_4_gram20_checked box30343_4_gram23_checked

def box30343_4_gram17 : Tree 12 := .split 0 0x0 4 7 (-70332766039555) box30343_4_gram18 box30343_4_gram19
private theorem box30343_4_gram17_checked : box30343_4_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box30343_4_gram17_run box30343_4_gram17_left_eq box30343_4_gram17_right_eq box30343_4_gram18_checked box30343_4_gram19_checked

private def box30343_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram16_right.bind (run row30343Orientation.signs 19 0x5021213032109184908474b154b1408180312130321081b4b17474b1213081b93197b17474b1))).map Grid.toRows)
private def box30343_4_gram26_run0 : Option (Grid 12) := box30343_4_gram26_run0Rows.map Grid.ofRows
private theorem box30343_4_gram26_run0_eq : (box30343_4_gram16_right.bind (run row30343Orientation.signs 19 0x5021213032109184908474b154b1408180312130321081b4b17474b1213081b93197b17474b1)) = box30343_4_gram26_run0 := by decide +kernel

private theorem box30343_4_gram26_run : box30343_4_gram16_right.bind (run row30343Orientation.signs 19 0x5021213032109184908474b154b1408180312130321081b4b17474b1213081b93197b17474b1) = box30343_4_gram26_run0 :=
  box30343_4_gram26_run0_eq

private def box30343_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram26_run0 0 0 4 7 (-48720810152591) false).map Grid.toRows)
private def box30343_4_gram26_left : Option (Grid 12) := box30343_4_gram26_leftRows.map Grid.ofRows
private theorem box30343_4_gram26_left_eq : splitChild? row30343Orientation.signs box30343_4_gram26_run0 0 0 4 7 (-48720810152591) false = box30343_4_gram26_left := by decide +kernel

private def box30343_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram26_run0 0 0 4 7 (-48720810152591) true).map Grid.toRows)
private def box30343_4_gram26_right : Option (Grid 12) := box30343_4_gram26_rightRows.map Grid.ofRows
private theorem box30343_4_gram26_right_eq : splitChild? row30343Orientation.signs box30343_4_gram26_run0 0 0 4 7 (-48720810152591) true = box30343_4_gram26_right := by decide +kernel

private def box30343_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram26_left.bind (run row30343Orientation.signs 32 0x40a8a098409890a680a6a086a9b4a0b4a894a974b043605274b1a0b140b1b091b051a04190318031a9b893b843b865a8b3973197b387a8b497b487b4a5b491b481b471b48794ba74b174a174))).map Grid.toRows)
private def box30343_4_gram27_run0 : Option (Grid 12) := box30343_4_gram27_run0Rows.map Grid.ofRows
private theorem box30343_4_gram27_run0_eq : (box30343_4_gram26_left.bind (run row30343Orientation.signs 32 0x40a8a098409890a680a6a086a9b4a0b4a894a974b043605274b1a0b140b1b091b051a04190318031a9b893b843b865a8b3973197b387a8b497b487b4a5b491b481b471b48794ba74b174a174)) = box30343_4_gram27_run0 := by decide +kernel

private def box30343_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram27_run0.bind (run row30343Orientation.signs 6 0x40a8a098409890a680a6a086))).map Grid.toRows)
private def box30343_4_gram27_run32 : Option (Grid 12) := box30343_4_gram27_run32Rows.map Grid.ofRows
private theorem box30343_4_gram27_run32_eq : (box30343_4_gram27_run0.bind (run row30343Orientation.signs 6 0x40a8a098409890a680a6a086)) = box30343_4_gram27_run32 := by decide +kernel

private theorem box30343_4_gram27_run : box30343_4_gram26_left.bind (run row30343Orientation.signs 38 0x40a8a098409890a680a6a086a9b4a0b4a894a974b043605274b1a0b140b1b091b051a04190318031a9b893b843b865a8b3973197b387a8b497b487b4a5b491b481b471b48794ba74b174a174) = box30343_4_gram27_run32 :=
  run_from_eq row30343Orientation.signs 32 6 0x40a8a098409890a680a6a086a9b4a0b4a894a974b043605274b1a0b140b1b091b051a04190318031a9b893b843b865a8b3973197b387a8b497b487b4a5b491b481b471b48794ba74b174a174 box30343_4_gram27_run0_eq (box30343_4_gram27_run32_eq)

def box30343_4_gram27 : Tree 12 := .close 38 0x40a8a098409890a680a6a086a9b4a0b4a894a974b043605274b1a0b140b1b091b051a04190318031a9b893b843b865a8b3973197b387a8b497b487b4a5b491b481b471b48794ba74b174a174
private theorem box30343_4_gram27_checked : box30343_4_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box30343_4_gram27_run (by decide +kernel)

private def box30343_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram26_right.bind (run row30343Orientation.signs 18 0x75b47043708354b1b091a0419031403143b8b3973197b38797b487b48794ba74b174a174))).map Grid.toRows)
private def box30343_4_gram28_run0 : Option (Grid 12) := box30343_4_gram28_run0Rows.map Grid.ofRows
private theorem box30343_4_gram28_run0_eq : (box30343_4_gram26_right.bind (run row30343Orientation.signs 18 0x75b47043708354b1b091a0419031403143b8b3973197b38797b487b48794ba74b174a174)) = box30343_4_gram28_run0 := by decide +kernel

private theorem box30343_4_gram28_run : box30343_4_gram26_right.bind (run row30343Orientation.signs 18 0x75b47043708354b1b091a0419031403143b8b3973197b38797b487b48794ba74b174a174) = box30343_4_gram28_run0 :=
  box30343_4_gram28_run0_eq

private def box30343_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram28_run0 0 0 1 7 (11615575691032) false).map Grid.toRows)
private def box30343_4_gram28_left : Option (Grid 12) := box30343_4_gram28_leftRows.map Grid.ofRows
private theorem box30343_4_gram28_left_eq : splitChild? row30343Orientation.signs box30343_4_gram28_run0 0 0 1 7 (11615575691032) false = box30343_4_gram28_left := by decide +kernel

private def box30343_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram28_run0 0 0 1 7 (11615575691032) true).map Grid.toRows)
private def box30343_4_gram28_right : Option (Grid 12) := box30343_4_gram28_rightRows.map Grid.ofRows
private theorem box30343_4_gram28_right_eq : splitChild? row30343Orientation.signs box30343_4_gram28_run0 0 0 1 7 (11615575691032) true = box30343_4_gram28_right := by decide +kernel

private def box30343_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram28_left.bind (run row30343Orientation.signs 31 0x109770939062605292715071723060a875b4a0b450b4b0848073a0b154717251b051705175b450b491845074b04354714071b05175b481b4b174a1745471))).map Grid.toRows)
private def box30343_4_gram29_run0 : Option (Grid 12) := box30343_4_gram29_run0Rows.map Grid.ofRows
private theorem box30343_4_gram29_run0_eq : (box30343_4_gram28_left.bind (run row30343Orientation.signs 31 0x109770939062605292715071723060a875b4a0b450b4b0848073a0b154717251b051705175b450b491845074b04354714071b05175b481b4b174a1745471)) = box30343_4_gram29_run0 := by decide +kernel

private theorem box30343_4_gram29_run : box30343_4_gram28_left.bind (run row30343Orientation.signs 31 0x109770939062605292715071723060a875b4a0b450b4b0848073a0b154717251b051705175b450b491845074b04354714071b05175b481b4b174a1745471) = box30343_4_gram29_run0 :=
  box30343_4_gram29_run0_eq

def box30343_4_gram29 : Tree 12 := .close 31 0x109770939062605292715071723060a875b4a0b450b4b0848073a0b154717251b051705175b450b491845074b04354714071b05175b481b4b174a1745471
private theorem box30343_4_gram29_checked : box30343_4_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box30343_4_gram29_run (by decide +kernel)

private def box30343_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram28_right.bind (run row30343Orientation.signs 32 0x109770939062605297b19271725160a872b5a8b475b4a0b460b450b491847193b04354b1a0b1ba7154714071b251b0517041803193b8b6a843973197a1b481b4b174a1745074b04397b1ba714071))).map Grid.toRows)
private def box30343_4_gram30_run0 : Option (Grid 12) := box30343_4_gram30_run0Rows.map Grid.ofRows
private theorem box30343_4_gram30_run0_eq : (box30343_4_gram28_right.bind (run row30343Orientation.signs 32 0x109770939062605297b19271725160a872b5a8b475b4a0b460b450b491847193b04354b1a0b1ba7154714071b251b0517041803193b8b6a843973197a1b481b4b174a1745074b04397b1ba714071)) = box30343_4_gram30_run0 := by decide +kernel

private def box30343_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram30_run0.bind (run row30343Orientation.signs 7 0x109770939062605297b192717251))).map Grid.toRows)
private def box30343_4_gram30_run32 : Option (Grid 12) := box30343_4_gram30_run32Rows.map Grid.ofRows
private theorem box30343_4_gram30_run32_eq : (box30343_4_gram30_run0.bind (run row30343Orientation.signs 7 0x109770939062605297b192717251)) = box30343_4_gram30_run32 := by decide +kernel

private theorem box30343_4_gram30_run : box30343_4_gram28_right.bind (run row30343Orientation.signs 39 0x109770939062605297b19271725160a872b5a8b475b4a0b460b450b491847193b04354b1a0b1ba7154714071b251b0517041803193b8b6a843973197a1b481b4b174a1745074b04397b1ba714071) = box30343_4_gram30_run32 :=
  run_from_eq row30343Orientation.signs 32 7 0x109770939062605297b19271725160a872b5a8b475b4a0b460b450b491847193b04354b1a0b1ba7154714071b251b0517041803193b8b6a843973197a1b481b4b174a1745074b04397b1ba714071 box30343_4_gram30_run0_eq (box30343_4_gram30_run32_eq)

def box30343_4_gram30 : Tree 12 := .close 39 0x109770939062605297b19271725160a872b5a8b475b4a0b460b450b491847193b04354b1a0b1ba7154714071b251b0517041803193b8b6a843973197a1b481b4b174a1745074b04397b1ba714071
private theorem box30343_4_gram30_checked : box30343_4_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box30343_4_gram30_run (by decide +kernel)

def box30343_4_gram28 : Tree 12 := .split 18 0x75b47043708354b1b091a0419031403143b8b3973197b38797b487b48794ba74b174a174 1 7 (11615575691032) box30343_4_gram29 box30343_4_gram30
private theorem box30343_4_gram28_checked : box30343_4_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box30343_4_gram28_run box30343_4_gram28_left_eq box30343_4_gram28_right_eq box30343_4_gram29_checked box30343_4_gram30_checked

def box30343_4_gram26 : Tree 12 := .split 19 0x5021213032109184908474b154b1408180312130321081b4b17474b1213081b93197b17474b1 4 7 (-48720810152591) box30343_4_gram27 box30343_4_gram28
private theorem box30343_4_gram26_checked : box30343_4_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box30343_4_gram26_run box30343_4_gram26_left_eq box30343_4_gram26_right_eq box30343_4_gram27_checked box30343_4_gram28_checked

def box30343_4_gram16 : Tree 12 := .split 0 0x0 1 7 (-12569361524594) box30343_4_gram17 box30343_4_gram26
theorem box30343_4_gram16_checked : box30343_4_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_4_gram16_run box30343_4_gram16_left_eq box30343_4_gram16_right_eq box30343_4_gram17_checked box30343_4_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
