module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box10.Bounds

/-! # Gram checks for row 30343 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_10_gram2_run : box30343_10_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_10_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_10_gram1_left

private def box30343_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram1_left 0 0 4 7 (-72139745292246) false).map Grid.toRows)
private def box30343_10_gram2_left : Option (Grid 12) := box30343_10_gram2_leftRows.map Grid.ofRows
private theorem box30343_10_gram2_left_eq : splitChild? row30343Orientation.signs box30343_10_gram1_left 0 0 4 7 (-72139745292246) false = box30343_10_gram2_left := by decide +kernel

private def box30343_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram1_left 0 0 4 7 (-72139745292246) true).map Grid.toRows)
private def box30343_10_gram2_right : Option (Grid 12) := box30343_10_gram2_rightRows.map Grid.ofRows
private theorem box30343_10_gram2_right_eq : splitChild? row30343Orientation.signs box30343_10_gram1_left 0 0 4 7 (-72139745292246) true = box30343_10_gram2_right := by decide +kernel

private def box30343_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram2_left.bind (run row30343Orientation.signs 32 0x74ba91a4ba74a1747193547174ba93b8b387a9b487b491a4ba74a174719374ba91a4ba74a17474baa9b476a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8439775b4ba74))).map Grid.toRows)
private def box30343_10_gram3_run0 : Option (Grid 12) := box30343_10_gram3_run0Rows.map Grid.ofRows
private theorem box30343_10_gram3_run0_eq : (box30343_10_gram2_left.bind (run row30343Orientation.signs 32 0x74ba91a4ba74a1747193547174ba93b8b387a9b487b491a4ba74a174719374ba91a4ba74a17474baa9b476a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8439775b4ba74)) = box30343_10_gram3_run0 := by decide +kernel

private def box30343_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram3_run0.bind (run row30343Orientation.signs 6 0x74ba91a4ba74a17471935471))).map Grid.toRows)
private def box30343_10_gram3_run32 : Option (Grid 12) := box30343_10_gram3_run32Rows.map Grid.ofRows
private theorem box30343_10_gram3_run32_eq : (box30343_10_gram3_run0.bind (run row30343Orientation.signs 6 0x74ba91a4ba74a17471935471)) = box30343_10_gram3_run32 := by decide +kernel

private theorem box30343_10_gram3_run : box30343_10_gram2_left.bind (run row30343Orientation.signs 38 0x74ba91a4ba74a1747193547174ba93b8b387a9b487b491a4ba74a174719374ba91a4ba74a17474baa9b476a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8439775b4ba74) = box30343_10_gram3_run32 :=
  run_from_eq row30343Orientation.signs 32 6 0x74ba91a4ba74a1747193547174ba93b8b387a9b487b491a4ba74a174719374ba91a4ba74a17474baa9b476a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8439775b4ba74 box30343_10_gram3_run0_eq (box30343_10_gram3_run32_eq)

private def box30343_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram3_run32 0 0 1 7 (-161980716296621) false).map Grid.toRows)
private def box30343_10_gram3_left : Option (Grid 12) := box30343_10_gram3_leftRows.map Grid.ofRows
private theorem box30343_10_gram3_left_eq : splitChild? row30343Orientation.signs box30343_10_gram3_run32 0 0 1 7 (-161980716296621) false = box30343_10_gram3_left := by decide +kernel

private def box30343_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram3_run32 0 0 1 7 (-161980716296621) true).map Grid.toRows)
private def box30343_10_gram3_right : Option (Grid 12) := box30343_10_gram3_rightRows.map Grid.ofRows
private theorem box30343_10_gram3_right_eq : splitChild? row30343Orientation.signs box30343_10_gram3_run32 0 0 1 7 (-161980716296621) true = box30343_10_gram3_right := by decide +kernel

private def box30343_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram3_left.bind (run row30343Orientation.signs 32 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4b2547254b1546052b3918071425175415341a041904170415431403193b843b865a850a853b7a1b73197b38742b672b5b295a9b487b4a5b495b485b475b4a1b481b471b491a4a894b694ba74b174b1547193b39175415341a041543174ba64a993b843b8b6a864a853b7a1b73197b38792a642a6a296a9b497b487b475b4a1b491a4a894ba74b174b154719354714071754153419531543174ba81b964a993b843b853b73197b387a9b497b487b475b4a1b491a4ba74a174b154719354717541))).map Grid.toRows)
private def box30343_10_gram4_run0 : Option (Grid 12) := box30343_10_gram4_run0Rows.map Grid.ofRows
private theorem box30343_10_gram4_run0_eq : (box30343_10_gram3_left.bind (run row30343Orientation.signs 32 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4b2547254b1546052b3918071425175415341a041904170415431403193b843b865a850a853b7a1b73197b38742b672b5b295a9b487b4a5b495b485b475b4a1b481b471b491a4a894b694ba74b174b1547193b39175415341a041543174ba64a993b843b8b6a864a853b7a1b73197b38792a642a6a296a9b497b487b475b4a1b491a4a894ba74b174b154719354714071754153419531543174ba81b964a993b843b853b73197b387a9b497b487b475b4a1b491a4ba74a174b154719354717541)) = box30343_10_gram4_run0 := by decide +kernel

private def box30343_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram4_run0.bind (run row30343Orientation.signs 32 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4b2547254b1546052b3918071425175415341a041904170415431403193b843b865a850a853b7a1b73197b38742b672b5b295a9b487b4a5b495b485b475b4a1b481b471b491a4a894b694ba74b174b1547193b39175415341a041543174ba64a993b843b8b6a864a853b7a1b73197b38792a642a6a296a9b497b487b475b4a1b4))).map Grid.toRows)
private def box30343_10_gram4_run32 : Option (Grid 12) := box30343_10_gram4_run32Rows.map Grid.ofRows
private theorem box30343_10_gram4_run32_eq : (box30343_10_gram4_run0.bind (run row30343Orientation.signs 32 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4b2547254b1546052b3918071425175415341a041904170415431403193b843b865a850a853b7a1b73197b38742b672b5b295a9b487b4a5b495b485b475b4a1b481b471b491a4a894b694ba74b174b1547193b39175415341a041543174ba64a993b843b8b6a864a853b7a1b73197b38792a642a6a296a9b497b487b475b4a1b4)) = box30343_10_gram4_run32 := by decide +kernel

private def box30343_10_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram4_run32.bind (run row30343Orientation.signs 32 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4b2547254b1546052b3918071425175415341a041904170415431403193b843b865a850a853b7a1b73197b38742b672b5b295a9b487b4a5b495b485b475b4a1b4))).map Grid.toRows)
private def box30343_10_gram4_run64 : Option (Grid 12) := box30343_10_gram4_run64Rows.map Grid.ofRows
private theorem box30343_10_gram4_run64_eq : (box30343_10_gram4_run32.bind (run row30343Orientation.signs 32 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4b2547254b1546052b3918071425175415341a041904170415431403193b843b865a850a853b7a1b73197b38742b672b5b295a9b487b4a5b495b485b475b4a1b4)) = box30343_10_gram4_run64 := by decide +kernel

private def box30343_10_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram4_run64.bind (run row30343Orientation.signs 32 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4))).map Grid.toRows)
private def box30343_10_gram4_run96 : Option (Grid 12) := box30343_10_gram4_run96Rows.map Grid.ofRows
private theorem box30343_10_gram4_run96_eq : (box30343_10_gram4_run64.bind (run row30343Orientation.signs 32 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4)) = box30343_10_gram4_run96 := by decide +kernel

private def box30343_10_gram4_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram4_run96.bind (run row30343Orientation.signs 16 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a8))).map Grid.toRows)
private def box30343_10_gram4_run128 : Option (Grid 12) := box30343_10_gram4_run128Rows.map Grid.ofRows
private theorem box30343_10_gram4_run128_eq : (box30343_10_gram4_run96.bind (run row30343Orientation.signs 16 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a8)) = box30343_10_gram4_run128 := by decide +kernel

private theorem box30343_10_gram4_run : box30343_10_gram3_left.bind (run row30343Orientation.signs 144 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4b2547254b1546052b3918071425175415341a041904170415431403193b843b865a850a853b7a1b73197b38742b672b5b295a9b487b4a5b495b485b475b4a1b481b471b491a4a894b694ba74b174b1547193b39175415341a041543174ba64a993b843b8b6a864a853b7a1b73197b38792a642a6a296a9b497b487b475b4a1b491a4a894ba74b174b154719354714071754153419531543174ba81b964a993b843b853b73197b387a9b497b487b475b4a1b491a4ba74a174b154719354717541) = box30343_10_gram4_run128 :=
  run_from_eq row30343Orientation.signs 32 112 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4b2547254b1546052b3918071425175415341a041904170415431403193b843b865a850a853b7a1b73197b38742b672b5b295a9b487b4a5b495b485b475b4a1b481b471b491a4a894b694ba74b174b1547193b39175415341a041543174ba64a993b843b8b6a864a853b7a1b73197b38792a642a6a296a9b497b487b475b4a1b491a4a894ba74b174b154719354714071754153419531543174ba81b964a993b843b853b73197b387a9b497b487b475b4a1b491a4ba74a174b154719354717541 box30343_10_gram4_run0_eq (run_from_eq row30343Orientation.signs 32 80 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4b2547254b1546052b3918071425175415341a041904170415431403193b843b865a850a853b7a1b73197b38742b672b5b295a9b487b4a5b495b485b475b4a1b481b471b491a4a894b694ba74b174b1547193b39175415341a041543174ba64a993b843b8b6a864a853b7a1b73197b38792a642a6a296a9b497b487b475b4a1b4 box30343_10_gram4_run32_eq (run_from_eq row30343Orientation.signs 32 48 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4b2547254b1546052b3918071425175415341a041904170415431403193b843b865a850a853b7a1b73197b38742b672b5b295a9b487b4a5b495b485b475b4a1b4 box30343_10_gram4_run64_eq (run_from_eq row30343Orientation.signs 32 16 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4 box30343_10_gram4_run96_eq (box30343_10_gram4_run128_eq))))

def box30343_10_gram4 : Tree 12 := .close 144 0xa865a5b485b4ba74a582658286525471745175415431821082ba21ba43b865a853b7a1b7b1a73197a296a5b485b475b4a1b481b471b491a4b254b154b39142517541534154319270821043b853b7a1b73197908742b690a675b4a1b471b491a4b2547254b1546052b3918071425175415341a041904170415431403193b843b865a850a853b7a1b73197b38742b672b5b295a9b487b4a5b495b485b475b4a1b481b471b491a4a894b694ba74b174b1547193b39175415341a041543174ba64a993b843b8b6a864a853b7a1b73197b38792a642a6a296a9b497b487b475b4a1b491a4a894ba74b174b154719354714071754153419531543174ba81b964a993b843b853b73197b387a9b497b487b475b4a1b491a4ba74a174b154719354717541
private theorem box30343_10_gram4_checked : box30343_10_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box30343_10_gram4_run (by decide +kernel)

private def box30343_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram3_right.bind (run row30343Orientation.signs 32 0x65a8508742b6a5b485b475b4b254547142b675b4b254547142b675b4b2545471425142b675b4547175b4547175b45471429682b5b29587b495b485b475b481a4a894b694a1748073547174ba64a9b6a876a864a892a6a9b475b4a8949584ba7454717041))).map Grid.toRows)
private def box30343_10_gram5_run0 : Option (Grid 12) := box30343_10_gram5_run0Rows.map Grid.ofRows
private theorem box30343_10_gram5_run0_eq : (box30343_10_gram3_right.bind (run row30343Orientation.signs 32 0x65a8508742b6a5b485b475b4b254547142b675b4b254547142b675b4b2545471425142b675b4547175b4547175b45471429682b5b29587b495b485b475b481a4a894b694a1748073547174ba64a9b6a876a864a892a6a9b475b4a8949584ba7454717041)) = box30343_10_gram5_run0 := by decide +kernel

private def box30343_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram5_run0.bind (run row30343Orientation.signs 18 0x65a8508742b6a5b485b475b4b254547142b675b4b254547142b675b4b2545471425142b6))).map Grid.toRows)
private def box30343_10_gram5_run32 : Option (Grid 12) := box30343_10_gram5_run32Rows.map Grid.ofRows
private theorem box30343_10_gram5_run32_eq : (box30343_10_gram5_run0.bind (run row30343Orientation.signs 18 0x65a8508742b6a5b485b475b4b254547142b675b4b254547142b675b4b2545471425142b6)) = box30343_10_gram5_run32 := by decide +kernel

private theorem box30343_10_gram5_run : box30343_10_gram3_right.bind (run row30343Orientation.signs 50 0x65a8508742b6a5b485b475b4b254547142b675b4b254547142b675b4b2545471425142b675b4547175b4547175b45471429682b5b29587b495b485b475b481a4a894b694a1748073547174ba64a9b6a876a864a892a6a9b475b4a8949584ba7454717041) = box30343_10_gram5_run32 :=
  run_from_eq row30343Orientation.signs 32 18 0x65a8508742b6a5b485b475b4b254547142b675b4b254547142b675b4b2545471425142b675b4547175b4547175b45471429682b5b29587b495b485b475b481a4a894b694a1748073547174ba64a9b6a876a864a892a6a9b475b4a8949584ba7454717041 box30343_10_gram5_run0_eq (box30343_10_gram5_run32_eq)

private def box30343_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram5_run32 0 0 4 7 (-87054152305698) false).map Grid.toRows)
private def box30343_10_gram5_left : Option (Grid 12) := box30343_10_gram5_leftRows.map Grid.ofRows
private theorem box30343_10_gram5_left_eq : splitChild? row30343Orientation.signs box30343_10_gram5_run32 0 0 4 7 (-87054152305698) false = box30343_10_gram5_left := by decide +kernel

private def box30343_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram5_run32 0 0 4 7 (-87054152305698) true).map Grid.toRows)
private def box30343_10_gram5_right : Option (Grid 12) := box30343_10_gram5_rightRows.map Grid.ofRows
private theorem box30343_10_gram5_right_eq : splitChild? row30343Orientation.signs box30343_10_gram5_run32 0 0 4 7 (-87054152305698) true = box30343_10_gram5_right := by decide +kernel

private def box30343_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram5_left.bind (run row30343Orientation.signs 27 0xa865a5b4ba74658286525471821074ba82ba21ba86b9b6a865a8a2b6a296807687b4a5b485b475b481b4ba74b174a174b15460525471))).map Grid.toRows)
private def box30343_10_gram6_run0 : Option (Grid 12) := box30343_10_gram6_run0Rows.map Grid.ofRows
private theorem box30343_10_gram6_run0_eq : (box30343_10_gram5_left.bind (run row30343Orientation.signs 27 0xa865a5b4ba74658286525471821074ba82ba21ba86b9b6a865a8a2b6a296807687b4a5b485b475b481b4ba74b174a174b15460525471)) = box30343_10_gram6_run0 := by decide +kernel

private theorem box30343_10_gram6_run : box30343_10_gram5_left.bind (run row30343Orientation.signs 27 0xa865a5b4ba74658286525471821074ba82ba21ba86b9b6a865a8a2b6a296807687b4a5b485b475b481b4ba74b174a174b15460525471) = box30343_10_gram6_run0 :=
  box30343_10_gram6_run0_eq

def box30343_10_gram6 : Tree 12 := .close 27 0xa865a5b4ba74658286525471821074ba82ba21ba86b9b6a865a8a2b6a296807687b4a5b485b475b481b4ba74b174a174b15460525471
private theorem box30343_10_gram6_checked : box30343_10_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box30343_10_gram6_run (by decide +kernel)

private def box30343_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram5_right.bind (run row30343Orientation.signs 32 0xa08686a5a5b485b460b4a894b654b0838073658260524052a0b1a08154718061b0517541a0414031821082ba21ba86b964a961a943b8b6a865a861a83197b3875087a2b6a2968076a9b4a8b497b487b4a5b485b475b4a1b481b471b491a461a4ba74b174a174b254b154b083506260525471425175417041))).map Grid.toRows)
private def box30343_10_gram7_run0 : Option (Grid 12) := box30343_10_gram7_run0Rows.map Grid.ofRows
private theorem box30343_10_gram7_run0_eq : (box30343_10_gram5_right.bind (run row30343Orientation.signs 32 0xa08686a5a5b485b460b4a894b654b0838073658260524052a0b1a08154718061b0517541a0414031821082ba21ba86b964a961a943b8b6a865a861a83197b3875087a2b6a2968076a9b4a8b497b487b4a5b485b475b4a1b481b471b491a461a4ba74b174a174b254b154b083506260525471425175417041)) = box30343_10_gram7_run0 := by decide +kernel

private def box30343_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram7_run0.bind (run row30343Orientation.signs 28 0xa08686a5a5b485b460b4a894b654b0838073658260524052a0b1a08154718061b0517541a0414031821082ba21ba86b964a961a943b8b6a8))).map Grid.toRows)
private def box30343_10_gram7_run32 : Option (Grid 12) := box30343_10_gram7_run32Rows.map Grid.ofRows
private theorem box30343_10_gram7_run32_eq : (box30343_10_gram7_run0.bind (run row30343Orientation.signs 28 0xa08686a5a5b485b460b4a894b654b0838073658260524052a0b1a08154718061b0517541a0414031821082ba21ba86b964a961a943b8b6a8)) = box30343_10_gram7_run32 := by decide +kernel

private theorem box30343_10_gram7_run : box30343_10_gram5_right.bind (run row30343Orientation.signs 60 0xa08686a5a5b485b460b4a894b654b0838073658260524052a0b1a08154718061b0517541a0414031821082ba21ba86b964a961a943b8b6a865a861a83197b3875087a2b6a2968076a9b4a8b497b487b4a5b485b475b4a1b481b471b491a461a4ba74b174a174b254b154b083506260525471425175417041) = box30343_10_gram7_run32 :=
  run_from_eq row30343Orientation.signs 32 28 0xa08686a5a5b485b460b4a894b654b0838073658260524052a0b1a08154718061b0517541a0414031821082ba21ba86b964a961a943b8b6a865a861a83197b3875087a2b6a2968076a9b4a8b497b487b4a5b485b475b4a1b481b471b491a461a4ba74b174a174b254b154b083506260525471425175417041 box30343_10_gram7_run0_eq (box30343_10_gram7_run32_eq)

def box30343_10_gram7 : Tree 12 := .close 60 0xa08686a5a5b485b460b4a894b654b0838073658260524052a0b1a08154718061b0517541a0414031821082ba21ba86b964a961a943b8b6a865a861a83197b3875087a2b6a2968076a9b4a8b497b487b4a5b485b475b4a1b481b471b491a461a4ba74b174a174b254b154b083506260525471425175417041
private theorem box30343_10_gram7_checked : box30343_10_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box30343_10_gram7_run (by decide +kernel)

def box30343_10_gram5 : Tree 12 := .split 50 0x65a8508742b6a5b485b475b4b254547142b675b4b254547142b675b4b2545471425142b675b4547175b4547175b45471429682b5b29587b495b485b475b481a4a894b694a1748073547174ba64a9b6a876a864a892a6a9b475b4a8949584ba7454717041 4 7 (-87054152305698) box30343_10_gram6 box30343_10_gram7
private theorem box30343_10_gram5_checked : box30343_10_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box30343_10_gram5_run box30343_10_gram5_left_eq box30343_10_gram5_right_eq box30343_10_gram6_checked box30343_10_gram7_checked

def box30343_10_gram3 : Tree 12 := .split 38 0x74ba91a4ba74a1747193547174ba93b8b387a9b487b491a4ba74a174719374ba91a4ba74a17474baa9b476a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8439775b4ba74 1 7 (-161980716296621) box30343_10_gram4 box30343_10_gram5
private theorem box30343_10_gram3_checked : box30343_10_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_10_gram3_run box30343_10_gram3_left_eq box30343_10_gram3_right_eq box30343_10_gram4_checked box30343_10_gram5_checked

private def box30343_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram2_right.bind (run row30343Orientation.signs 7 0x75b454b1b15454b18794b1747541))).map Grid.toRows)
private def box30343_10_gram8_run0 : Option (Grid 12) := box30343_10_gram8_run0Rows.map Grid.ofRows
private theorem box30343_10_gram8_run0_eq : (box30343_10_gram2_right.bind (run row30343Orientation.signs 7 0x75b454b1b15454b18794b1747541)) = box30343_10_gram8_run0 := by decide +kernel

private theorem box30343_10_gram8_run : box30343_10_gram2_right.bind (run row30343Orientation.signs 7 0x75b454b1b15454b18794b1747541) = box30343_10_gram8_run0 :=
  box30343_10_gram8_run0_eq

private def box30343_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram8_run0 0 0 1 7 (-163478495560082) false).map Grid.toRows)
private def box30343_10_gram8_left : Option (Grid 12) := box30343_10_gram8_leftRows.map Grid.ofRows
private theorem box30343_10_gram8_left_eq : splitChild? row30343Orientation.signs box30343_10_gram8_run0 0 0 1 7 (-163478495560082) false = box30343_10_gram8_left := by decide +kernel

private def box30343_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram8_run0 0 0 1 7 (-163478495560082) true).map Grid.toRows)
private def box30343_10_gram8_right : Option (Grid 12) := box30343_10_gram8_rightRows.map Grid.ofRows
private theorem box30343_10_gram8_right_eq : splitChild? row30343Orientation.signs box30343_10_gram8_run0 0 0 1 7 (-163478495560082) true = box30343_10_gram8_right := by decide +kernel

private def box30343_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram8_left.bind (run row30343Orientation.signs 14 0x534143b854b753b73197b38797b487b475b471b4b154547174517541))).map Grid.toRows)
private def box30343_10_gram9_run0 : Option (Grid 12) := box30343_10_gram9_run0Rows.map Grid.ofRows
private theorem box30343_10_gram9_run0_eq : (box30343_10_gram8_left.bind (run row30343Orientation.signs 14 0x534143b854b753b73197b38797b487b475b471b4b154547174517541)) = box30343_10_gram9_run0 := by decide +kernel

private theorem box30343_10_gram9_run : box30343_10_gram8_left.bind (run row30343Orientation.signs 14 0x534143b854b753b73197b38797b487b475b471b4b154547174517541) = box30343_10_gram9_run0 :=
  box30343_10_gram9_run0_eq

def box30343_10_gram9 : Tree 12 := .close 14 0x534143b854b753b73197b38797b487b475b471b4b154547174517541
private theorem box30343_10_gram9_checked : box30343_10_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box30343_10_gram9_run (by decide +kernel)

private def box30343_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram8_right.bind (run row30343Orientation.signs 12 0x71b4b1545471745175b471b4b15454717451754175b45471))).map Grid.toRows)
private def box30343_10_gram10_run0 : Option (Grid 12) := box30343_10_gram10_run0Rows.map Grid.ofRows
private theorem box30343_10_gram10_run0_eq : (box30343_10_gram8_right.bind (run row30343Orientation.signs 12 0x71b4b1545471745175b471b4b15454717451754175b45471)) = box30343_10_gram10_run0 := by decide +kernel

private theorem box30343_10_gram10_run : box30343_10_gram8_right.bind (run row30343Orientation.signs 12 0x71b4b1545471745175b471b4b15454717451754175b45471) = box30343_10_gram10_run0 :=
  box30343_10_gram10_run0_eq

def box30343_10_gram10 : Tree 12 := .close 12 0x71b4b1545471745175b471b4b15454717451754175b45471
private theorem box30343_10_gram10_checked : box30343_10_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box30343_10_gram10_run (by decide +kernel)

def box30343_10_gram8 : Tree 12 := .split 7 0x75b454b1b15454b18794b1747541 1 7 (-163478495560082) box30343_10_gram9 box30343_10_gram10
private theorem box30343_10_gram8_checked : box30343_10_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box30343_10_gram8_run box30343_10_gram8_left_eq box30343_10_gram8_right_eq box30343_10_gram9_checked box30343_10_gram10_checked

def box30343_10_gram2 : Tree 12 := .split 0 0x0 4 7 (-72139745292246) box30343_10_gram3 box30343_10_gram8
theorem box30343_10_gram2_checked : box30343_10_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_10_gram2_run box30343_10_gram2_left_eq box30343_10_gram2_right_eq box30343_10_gram3_checked box30343_10_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
