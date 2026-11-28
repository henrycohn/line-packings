module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11137_5_start : Option (Grid 12) := box11137_5_startRows.map Grid.ofRows
private theorem box11137_5_start_eq : (some (angleStart row11137Pattern row11137Cuts (205635062673177, 206004498580110))) = box11137_5_start := by decide +kernel

private def box11137_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_5_start.bind (run row11137Orientation.signs 20 0x402121405197a187b08381434381b3a895b7b3a793a753a7ba9782a493846384b184a08381435142))).map Grid.toRows)
private def box11137_5_gram0_run0 : Option (Grid 12) := box11137_5_gram0_run0Rows.map Grid.ofRows
private theorem box11137_5_gram0_run0_eq : (box11137_5_start.bind (run row11137Orientation.signs 20 0x402121405197a187b08381434381b3a895b7b3a793a753a7ba9782a493846384b184a08381435142)) = box11137_5_gram0_run0 := by decide +kernel

private theorem box11137_5_gram0_run : box11137_5_start.bind (run row11137Orientation.signs 20 0x402121405197a187b08381434381b3a895b7b3a793a753a7ba9782a493846384b184a08381435142) = box11137_5_gram0_run0 :=
  box11137_5_gram0_run0_eq

private def box11137_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_5_gram0_run0 0 0 1 10 (100366559554932) false).map Grid.toRows)
private def box11137_5_gram0_left : Option (Grid 12) := box11137_5_gram0_leftRows.map Grid.ofRows
private theorem box11137_5_gram0_left_eq : splitChild? row11137Orientation.signs box11137_5_gram0_run0 0 0 1 10 (100366559554932) false = box11137_5_gram0_left := by decide +kernel

private def box11137_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_5_gram0_run0 0 0 1 10 (100366559554932) true).map Grid.toRows)
private def box11137_5_gram0_right : Option (Grid 12) := box11137_5_gram0_rightRows.map Grid.ofRows
private theorem box11137_5_gram0_right_eq : splitChild? row11137Orientation.signs box11137_5_gram0_run0 0 0 1 10 (100366559554932) true = box11137_5_gram0_right := by decide +kernel

private def box11137_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_5_gram0_left.bind (run row11137Orientation.signs 32 0xa052a032503232a1a23121a0a1205310a210321053a950a990b893a72176a2b572b5b0a5a96498647183a083b2438143b4814381a671b07190418431b031a0318031403151a0214043103210b3a8ba97b19751975097b175a964a16491a381a371a390a370a3814340a1a6719071a6419041a0312140431091a781a761a4a16471a370a340a1a671a031))).map Grid.toRows)
private def box11137_5_gram1_run0 : Option (Grid 12) := box11137_5_gram1_run0Rows.map Grid.ofRows
private theorem box11137_5_gram1_run0_eq : (box11137_5_gram0_left.bind (run row11137Orientation.signs 32 0xa052a032503232a1a23121a0a1205310a210321053a950a990b893a72176a2b572b5b0a5a96498647183a083b2438143b4814381a671b07190418431b031a0318031403151a0214043103210b3a8ba97b19751975097b175a964a16491a381a371a390a370a3814340a1a6719071a6419041a0312140431091a781a761a4a16471a370a340a1a671a031)) = box11137_5_gram1_run0 := by decide +kernel

private def box11137_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_5_gram1_run0.bind (run row11137Orientation.signs 32 0xa052a032503232a1a23121a0a1205310a210321053a950a990b893a72176a2b572b5b0a5a96498647183a083b2438143b4814381a671b07190418431b031a0318031403151a021404310))).map Grid.toRows)
private def box11137_5_gram1_run32 : Option (Grid 12) := box11137_5_gram1_run32Rows.map Grid.ofRows
private theorem box11137_5_gram1_run32_eq : (box11137_5_gram1_run0.bind (run row11137Orientation.signs 32 0xa052a032503232a1a23121a0a1205310a210321053a950a990b893a72176a2b572b5b0a5a96498647183a083b2438143b4814381a671b07190418431b031a0318031403151a021404310)) = box11137_5_gram1_run32 := by decide +kernel

private def box11137_5_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_5_gram1_run32.bind (run row11137Orientation.signs 5 0xa052a032503232a1a231))).map Grid.toRows)
private def box11137_5_gram1_run64 : Option (Grid 12) := box11137_5_gram1_run64Rows.map Grid.ofRows
private theorem box11137_5_gram1_run64_eq : (box11137_5_gram1_run32.bind (run row11137Orientation.signs 5 0xa052a032503232a1a231)) = box11137_5_gram1_run64 := by decide +kernel

private theorem box11137_5_gram1_run : box11137_5_gram0_left.bind (run row11137Orientation.signs 69 0xa052a032503232a1a23121a0a1205310a210321053a950a990b893a72176a2b572b5b0a5a96498647183a083b2438143b4814381a671b07190418431b031a0318031403151a0214043103210b3a8ba97b19751975097b175a964a16491a381a371a390a370a3814340a1a6719071a6419041a0312140431091a781a761a4a16471a370a340a1a671a031) = box11137_5_gram1_run64 :=
  run_from_eq row11137Orientation.signs 32 37 0xa052a032503232a1a23121a0a1205310a210321053a950a990b893a72176a2b572b5b0a5a96498647183a083b2438143b4814381a671b07190418431b031a0318031403151a0214043103210b3a8ba97b19751975097b175a964a16491a381a371a390a370a3814340a1a6719071a6419041a0312140431091a781a761a4a16471a370a340a1a671a031 box11137_5_gram1_run0_eq (run_from_eq row11137Orientation.signs 32 5 0xa052a032503232a1a23121a0a1205310a210321053a950a990b893a72176a2b572b5b0a5a96498647183a083b2438143b4814381a671b07190418431b031a0318031403151a021404310 box11137_5_gram1_run32_eq (box11137_5_gram1_run64_eq))

def box11137_5_gram1 : Tree 12 := .close 69 0xa052a032503232a1a23121a0a1205310a210321053a950a990b893a72176a2b572b5b0a5a96498647183a083b2438143b4814381a671b07190418431b031a0318031403151a0214043103210b3a8ba97b19751975097b175a964a16491a381a371a390a370a3814340a1a6719071a6419041a0312140431091a781a761a4a16471a370a340a1a671a031
private theorem box11137_5_gram1_checked : box11137_5_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box11137_5_gram1_run (by decide +kernel)

private def box11137_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_5_gram0_right.bind (run row11137Orientation.signs 4 0x72a33210904181a3))).map Grid.toRows)
private def box11137_5_gram2_run0 : Option (Grid 12) := box11137_5_gram2_run0Rows.map Grid.ofRows
private theorem box11137_5_gram2_run0_eq : (box11137_5_gram0_right.bind (run row11137Orientation.signs 4 0x72a33210904181a3)) = box11137_5_gram2_run0 := by decide +kernel

private theorem box11137_5_gram2_run : box11137_5_gram0_right.bind (run row11137Orientation.signs 4 0x72a33210904181a3) = box11137_5_gram2_run0 :=
  box11137_5_gram2_run0_eq

private def box11137_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_5_gram2_run0 0 0 1 10 (136012725818098) false).map Grid.toRows)
private def box11137_5_gram2_left : Option (Grid 12) := box11137_5_gram2_leftRows.map Grid.ofRows
private theorem box11137_5_gram2_left_eq : splitChild? row11137Orientation.signs box11137_5_gram2_run0 0 0 1 10 (136012725818098) false = box11137_5_gram2_left := by decide +kernel

private def box11137_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_5_gram2_run0 0 0 1 10 (136012725818098) true).map Grid.toRows)
private def box11137_5_gram2_right : Option (Grid 12) := box11137_5_gram2_rightRows.map Grid.ofRows
private theorem box11137_5_gram2_right_eq : splitChild? row11137Orientation.signs box11137_5_gram2_run0 0 0 1 10 (136012725818098) true = box11137_5_gram2_right := by decide +kernel

private def box11137_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_5_gram2_left.bind (run row11137Orientation.signs 1 0xb175))).map Grid.toRows)
private def box11137_5_gram3_run0 : Option (Grid 12) := box11137_5_gram3_run0Rows.map Grid.ofRows
private theorem box11137_5_gram3_run0_eq : (box11137_5_gram2_left.bind (run row11137Orientation.signs 1 0xb175)) = box11137_5_gram3_run0 := by decide +kernel

private theorem box11137_5_gram3_run : box11137_5_gram2_left.bind (run row11137Orientation.signs 1 0xb175) = box11137_5_gram3_run0 :=
  box11137_5_gram3_run0_eq

private def box11137_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_5_gram3_run0 0 0 1 10 (118189642686515) false).map Grid.toRows)
private def box11137_5_gram3_left : Option (Grid 12) := box11137_5_gram3_leftRows.map Grid.ofRows
private theorem box11137_5_gram3_left_eq : splitChild? row11137Orientation.signs box11137_5_gram3_run0 0 0 1 10 (118189642686515) false = box11137_5_gram3_left := by decide +kernel

private def box11137_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_5_gram3_run0 0 0 1 10 (118189642686515) true).map Grid.toRows)
private def box11137_5_gram3_right : Option (Grid 12) := box11137_5_gram3_rightRows.map Grid.ofRows
private theorem box11137_5_gram3_right_eq : splitChild? row11137Orientation.signs box11137_5_gram3_run0 0 0 1 10 (118189642686515) true = box11137_5_gram3_right := by decide +kernel

private def box11137_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_5_gram3_left.bind (run row11137Orientation.signs 18 0x6052653253a150a160818671657151a03240431063a781a7519771a350a140a1a671a031))).map Grid.toRows)
private def box11137_5_gram4_run0 : Option (Grid 12) := box11137_5_gram4_run0Rows.map Grid.ofRows
private theorem box11137_5_gram4_run0_eq : (box11137_5_gram3_left.bind (run row11137Orientation.signs 18 0x6052653253a150a160818671657151a03240431063a781a7519771a350a140a1a671a031)) = box11137_5_gram4_run0 := by decide +kernel

private theorem box11137_5_gram4_run : box11137_5_gram3_left.bind (run row11137Orientation.signs 18 0x6052653253a150a160818671657151a03240431063a781a7519771a350a140a1a671a031) = box11137_5_gram4_run0 :=
  box11137_5_gram4_run0_eq

def box11137_5_gram4 : Tree 12 := .close 18 0x6052653253a150a160818671657151a03240431063a781a7519771a350a140a1a671a031
private theorem box11137_5_gram4_checked : box11137_5_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box11137_5_gram4_run (by decide +kernel)

private def box11137_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_5_gram3_right.bind (run row11137Orientation.signs 4 0x9041b183408181a3))).map Grid.toRows)
private def box11137_5_gram5_run0 : Option (Grid 12) := box11137_5_gram5_run0Rows.map Grid.ofRows
private theorem box11137_5_gram5_run0_eq : (box11137_5_gram3_right.bind (run row11137Orientation.signs 4 0x9041b183408181a3)) = box11137_5_gram5_run0 := by decide +kernel

private theorem box11137_5_gram5_run : box11137_5_gram3_right.bind (run row11137Orientation.signs 4 0x9041b183408181a3) = box11137_5_gram5_run0 :=
  box11137_5_gram5_run0_eq

private def box11137_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_5_gram5_run0 0 0 1 10 (127101184252306) false).map Grid.toRows)
private def box11137_5_gram5_left : Option (Grid 12) := box11137_5_gram5_leftRows.map Grid.ofRows
private theorem box11137_5_gram5_left_eq : splitChild? row11137Orientation.signs box11137_5_gram5_run0 0 0 1 10 (127101184252306) false = box11137_5_gram5_left := by decide +kernel

private def box11137_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_5_gram5_run0 0 0 1 10 (127101184252306) true).map Grid.toRows)
private def box11137_5_gram5_right : Option (Grid 12) := box11137_5_gram5_rightRows.map Grid.ofRows
private theorem box11137_5_gram5_right_eq : splitChild? row11137Orientation.signs box11137_5_gram5_run0 0 0 1 10 (127101184252306) true = box11137_5_gram5_right := by decide +kernel

private def box11137_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_5_gram5_left.bind (run row11137Orientation.signs 21 0x42b8b497b49682b5b2a5976484a374a3b243a243824343a174814381b6713240b4a781a7b17571a343a1))).map Grid.toRows)
private def box11137_5_gram6_run0 : Option (Grid 12) := box11137_5_gram6_run0Rows.map Grid.ofRows
private theorem box11137_5_gram6_run0_eq : (box11137_5_gram5_left.bind (run row11137Orientation.signs 21 0x42b8b497b49682b5b2a5976484a374a3b243a243824343a174814381b6713240b4a781a7b17571a343a1)) = box11137_5_gram6_run0 := by decide +kernel

private theorem box11137_5_gram6_run : box11137_5_gram5_left.bind (run row11137Orientation.signs 21 0x42b8b497b49682b5b2a5976484a374a3b243a243824343a174814381b6713240b4a781a7b17571a343a1) = box11137_5_gram6_run0 :=
  box11137_5_gram6_run0_eq

def box11137_5_gram6 : Tree 12 := .close 21 0x42b8b497b49682b5b2a5976484a374a3b243a243824343a174814381b6713240b4a781a7b17571a343a1
private theorem box11137_5_gram6_checked : box11137_5_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box11137_5_gram6_run (by decide +kernel)

private def box11137_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_5_gram5_right.bind (run row11137Orientation.signs 32 0x312032baa2b8b3a8a2b582a521a4b2a382a3ba83b342ba323210b496a2b521a4b694b2a3ba83b34221303210b496a2b5b6756532b24021303210b496217672b5b694b073b24353627062b052b3426532213053203210b2a8b4962176a2b572b582a5b694b243213050a9b496a2b5b694b2435043536254a18240324051a9b4965062b68160814081867163a761a4b1a381a390a343a1a671a041a031))).map Grid.toRows)
private def box11137_5_gram7_run0 : Option (Grid 12) := box11137_5_gram7_run0Rows.map Grid.ofRows
private theorem box11137_5_gram7_run0_eq : (box11137_5_gram5_right.bind (run row11137Orientation.signs 32 0x312032baa2b8b3a8a2b582a521a4b2a382a3ba83b342ba323210b496a2b521a4b694b2a3ba83b34221303210b496a2b5b6756532b24021303210b496217672b5b694b073b24353627062b052b3426532213053203210b2a8b4962176a2b572b582a5b694b243213050a9b496a2b5b694b2435043536254a18240324051a9b4965062b68160814081867163a761a4b1a381a390a343a1a671a041a031)) = box11137_5_gram7_run0 := by decide +kernel

private def box11137_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_5_gram7_run0.bind (run row11137Orientation.signs 32 0x312032baa2b8b3a8a2b582a521a4b2a382a3ba83b342ba323210b496a2b521a4b694b2a3ba83b34221303210b496a2b5b6756532b24021303210b496217672b5b694b073b24353627062b052b3426532213053203210b2a8b4962176))).map Grid.toRows)
private def box11137_5_gram7_run32 : Option (Grid 12) := box11137_5_gram7_run32Rows.map Grid.ofRows
private theorem box11137_5_gram7_run32_eq : (box11137_5_gram7_run0.bind (run row11137Orientation.signs 32 0x312032baa2b8b3a8a2b582a521a4b2a382a3ba83b342ba323210b496a2b521a4b694b2a3ba83b34221303210b496a2b5b6756532b24021303210b496217672b5b694b073b24353627062b052b3426532213053203210b2a8b4962176)) = box11137_5_gram7_run32 := by decide +kernel

private def box11137_5_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_5_gram7_run32.bind (run row11137Orientation.signs 14 0x312032baa2b8b3a8a2b582a521a4b2a382a3ba83b342ba323210b496))).map Grid.toRows)
private def box11137_5_gram7_run64 : Option (Grid 12) := box11137_5_gram7_run64Rows.map Grid.ofRows
private theorem box11137_5_gram7_run64_eq : (box11137_5_gram7_run32.bind (run row11137Orientation.signs 14 0x312032baa2b8b3a8a2b582a521a4b2a382a3ba83b342ba323210b496)) = box11137_5_gram7_run64 := by decide +kernel

private theorem box11137_5_gram7_run : box11137_5_gram5_right.bind (run row11137Orientation.signs 78 0x312032baa2b8b3a8a2b582a521a4b2a382a3ba83b342ba323210b496a2b521a4b694b2a3ba83b34221303210b496a2b5b6756532b24021303210b496217672b5b694b073b24353627062b052b3426532213053203210b2a8b4962176a2b572b582a5b694b243213050a9b496a2b5b694b2435043536254a18240324051a9b4965062b68160814081867163a761a4b1a381a390a343a1a671a041a031) = box11137_5_gram7_run64 :=
  run_from_eq row11137Orientation.signs 32 46 0x312032baa2b8b3a8a2b582a521a4b2a382a3ba83b342ba323210b496a2b521a4b694b2a3ba83b34221303210b496a2b5b6756532b24021303210b496217672b5b694b073b24353627062b052b3426532213053203210b2a8b4962176a2b572b582a5b694b243213050a9b496a2b5b694b2435043536254a18240324051a9b4965062b68160814081867163a761a4b1a381a390a343a1a671a041a031 box11137_5_gram7_run0_eq (run_from_eq row11137Orientation.signs 32 14 0x312032baa2b8b3a8a2b582a521a4b2a382a3ba83b342ba323210b496a2b521a4b694b2a3ba83b34221303210b496a2b5b6756532b24021303210b496217672b5b694b073b24353627062b052b3426532213053203210b2a8b4962176 box11137_5_gram7_run32_eq (box11137_5_gram7_run64_eq))

def box11137_5_gram7 : Tree 12 := .close 78 0x312032baa2b8b3a8a2b582a521a4b2a382a3ba83b342ba323210b496a2b521a4b694b2a3ba83b34221303210b496a2b5b6756532b24021303210b496217672b5b694b073b24353627062b052b3426532213053203210b2a8b4962176a2b572b582a5b694b243213050a9b496a2b5b694b2435043536254a18240324051a9b4965062b68160814081867163a761a4b1a381a390a343a1a671a041a031
private theorem box11137_5_gram7_checked : box11137_5_gram7.checkToFrom row11137Orientation.signs (fun _ => false) box11137_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box11137_5_gram7_run (by decide +kernel)

def box11137_5_gram5 : Tree 12 := .split 4 0x9041b183408181a3 1 10 (127101184252306) box11137_5_gram6 box11137_5_gram7
private theorem box11137_5_gram5_checked : box11137_5_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box11137_5_gram5_run box11137_5_gram5_left_eq box11137_5_gram5_right_eq box11137_5_gram6_checked box11137_5_gram7_checked

def box11137_5_gram3 : Tree 12 := .split 1 0xb175 1 10 (118189642686515) box11137_5_gram4 box11137_5_gram5
private theorem box11137_5_gram3_checked : box11137_5_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11137_5_gram3_run box11137_5_gram3_left_eq box11137_5_gram3_right_eq box11137_5_gram4_checked box11137_5_gram5_checked

private def box11137_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_5_gram2_right.bind (run row11137Orientation.signs 30 0x40b8b496b694b042b24084b9b4969864b0738073b052b681708140818671b2717261214050a9b17561a4b1a381a371a390a370a340a1a671a041a031))).map Grid.toRows)
private def box11137_5_gram8_run0 : Option (Grid 12) := box11137_5_gram8_run0Rows.map Grid.ofRows
private theorem box11137_5_gram8_run0_eq : (box11137_5_gram2_right.bind (run row11137Orientation.signs 30 0x40b8b496b694b042b24084b9b4969864b0738073b052b681708140818671b2717261214050a9b17561a4b1a381a371a390a370a340a1a671a041a031)) = box11137_5_gram8_run0 := by decide +kernel

private theorem box11137_5_gram8_run : box11137_5_gram2_right.bind (run row11137Orientation.signs 30 0x40b8b496b694b042b24084b9b4969864b0738073b052b681708140818671b2717261214050a9b17561a4b1a381a371a390a370a340a1a671a041a031) = box11137_5_gram8_run0 :=
  box11137_5_gram8_run0_eq

def box11137_5_gram8 : Tree 12 := .close 30 0x40b8b496b694b042b24084b9b4969864b0738073b052b681708140818671b2717261214050a9b17561a4b1a381a371a390a370a340a1a671a041a031
private theorem box11137_5_gram8_checked : box11137_5_gram8.checkToFrom row11137Orientation.signs (fun _ => false) box11137_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box11137_5_gram8_run (by decide +kernel)

def box11137_5_gram2 : Tree 12 := .split 4 0x72a33210904181a3 1 10 (136012725818098) box11137_5_gram3 box11137_5_gram8
private theorem box11137_5_gram2_checked : box11137_5_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_5_gram2_run box11137_5_gram2_left_eq box11137_5_gram2_right_eq box11137_5_gram3_checked box11137_5_gram8_checked

def box11137_5_gram0 : Tree 12 := .split 20 0x402121405197a187b08381434381b3a895b7b3a793a753a7ba9782a493846384b184a08381435142 1 10 (100366559554932) box11137_5_gram1 box11137_5_gram2
private theorem box11137_5_gram0_checked : box11137_5_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_5_start = true :=
  Tree.checkToFrom_split_eq box11137_5_gram0_run box11137_5_gram0_left_eq box11137_5_gram0_right_eq box11137_5_gram1_checked box11137_5_gram2_checked

def box11137_5 : CoherenceTree 12 := .box box11137_5_gram0

theorem box11137_5_checked : box11137_5.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11137_5_gram0)
    box11137_5_start_eq box11137_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
