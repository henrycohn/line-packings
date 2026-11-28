module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

/-! # Gram checks for row 21995 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram49_left.bind (run row21995Orientation.signs 2 0x21505310))).map Grid.toRows)
private def box21995_5_gram50_run0 : Option (Grid 12) := box21995_5_gram50_run0Rows.map Grid.ofRows
private theorem box21995_5_gram50_run0_eq : (box21995_5_gram49_left.bind (run row21995Orientation.signs 2 0x21505310)) = box21995_5_gram50_run0 := by decide +kernel

private theorem box21995_5_gram50_run : box21995_5_gram49_left.bind (run row21995Orientation.signs 2 0x21505310) = box21995_5_gram50_run0 :=
  box21995_5_gram50_run0_eq

private def box21995_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram50_run0 0 0 1 11 (100805217387496) false).map Grid.toRows)
private def box21995_5_gram50_left : Option (Grid 12) := box21995_5_gram50_leftRows.map Grid.ofRows
private theorem box21995_5_gram50_left_eq : splitChild? row21995Orientation.signs box21995_5_gram50_run0 0 0 1 11 (100805217387496) false = box21995_5_gram50_left := by decide +kernel

private def box21995_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram50_run0 0 0 1 11 (100805217387496) true).map Grid.toRows)
private def box21995_5_gram50_right : Option (Grid 12) := box21995_5_gram50_rightRows.map Grid.ofRows
private theorem box21995_5_gram50_right_eq : splitChild? row21995Orientation.signs box21995_5_gram50_run0 0 0 1 11 (100805217387496) true = box21995_5_gram50_right := by decide +kernel

private def box21995_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram50_left.bind (run row21995Orientation.signs 8 0x7385753273857532b6907385b0513210))).map Grid.toRows)
private def box21995_5_gram51_run0 : Option (Grid 12) := box21995_5_gram51_run0Rows.map Grid.ofRows
private theorem box21995_5_gram51_run0_eq : (box21995_5_gram50_left.bind (run row21995Orientation.signs 8 0x7385753273857532b6907385b0513210)) = box21995_5_gram51_run0 := by decide +kernel

private theorem box21995_5_gram51_run : box21995_5_gram50_left.bind (run row21995Orientation.signs 8 0x7385753273857532b6907385b0513210) = box21995_5_gram51_run0 :=
  box21995_5_gram51_run0_eq

private def box21995_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram51_run0 0 0 0 5 (173705417565943) false).map Grid.toRows)
private def box21995_5_gram51_left : Option (Grid 12) := box21995_5_gram51_leftRows.map Grid.ofRows
private theorem box21995_5_gram51_left_eq : splitChild? row21995Orientation.signs box21995_5_gram51_run0 0 0 0 5 (173705417565943) false = box21995_5_gram51_left := by decide +kernel

private def box21995_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram51_run0 0 0 0 5 (173705417565943) true).map Grid.toRows)
private def box21995_5_gram51_right : Option (Grid 12) := box21995_5_gram51_rightRows.map Grid.ofRows
private theorem box21995_5_gram51_right_eq : splitChild? row21995Orientation.signs box21995_5_gram51_run0 0 0 0 5 (173705417565943) true = box21995_5_gram51_right := by decide +kernel

private def box21995_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram51_left.bind (run row21995Orientation.signs 32 0xb475b453753274b1b78154714371745174ba71bab4a773854375a16461b2b7327532713285b174b154b1b781b251a6b0b4602130321074baa08773858153715380537053a8b2a0b2b7327532713285b1b251b690b490213032107385825381537532b351b051325021505310))).map Grid.toRows)
private def box21995_5_gram52_run0 : Option (Grid 12) := box21995_5_gram52_run0Rows.map Grid.ofRows
private theorem box21995_5_gram52_run0_eq : (box21995_5_gram51_left.bind (run row21995Orientation.signs 32 0xb475b453753274b1b78154714371745174ba71bab4a773854375a16461b2b7327532713285b174b154b1b781b251a6b0b4602130321074baa08773858153715380537053a8b2a0b2b7327532713285b1b251b690b490213032107385825381537532b351b051325021505310)) = box21995_5_gram52_run0 := by decide +kernel

private def box21995_5_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram52_run0.bind (run row21995Orientation.signs 22 0xb475b453753274b1b78154714371745174ba71bab4a773854375a16461b2b7327532713285b174b154b1b781))).map Grid.toRows)
private def box21995_5_gram52_run32 : Option (Grid 12) := box21995_5_gram52_run32Rows.map Grid.ofRows
private theorem box21995_5_gram52_run32_eq : (box21995_5_gram52_run0.bind (run row21995Orientation.signs 22 0xb475b453753274b1b78154714371745174ba71bab4a773854375a16461b2b7327532713285b174b154b1b781)) = box21995_5_gram52_run32 := by decide +kernel

private theorem box21995_5_gram52_run : box21995_5_gram51_left.bind (run row21995Orientation.signs 54 0xb475b453753274b1b78154714371745174ba71bab4a773854375a16461b2b7327532713285b174b154b1b781b251a6b0b4602130321074baa08773858153715380537053a8b2a0b2b7327532713285b1b251b690b490213032107385825381537532b351b051325021505310) = box21995_5_gram52_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0xb475b453753274b1b78154714371745174ba71bab4a773854375a16461b2b7327532713285b174b154b1b781b251a6b0b4602130321074baa08773858153715380537053a8b2a0b2b7327532713285b1b251b690b490213032107385825381537532b351b051325021505310 box21995_5_gram52_run0_eq (box21995_5_gram52_run32_eq)

def box21995_5_gram52 : Tree 12 := .close 54 0xb475b453753274b1b78154714371745174ba71bab4a773854375a16461b2b7327532713285b174b154b1b781b251a6b0b4602130321074baa08773858153715380537053a8b2a0b2b7327532713285b1b251b690b490213032107385825381537532b351b051325021505310
private theorem box21995_5_gram52_checked : box21995_5_gram52.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram52_run (by decide +kernel)

private def box21995_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram51_right.bind (run row21995Orientation.signs 18 0x74507385978370537532738575327385753254b1b4603210738598b3b351b05121505310))).map Grid.toRows)
private def box21995_5_gram53_run0 : Option (Grid 12) := box21995_5_gram53_run0Rows.map Grid.ofRows
private theorem box21995_5_gram53_run0_eq : (box21995_5_gram51_right.bind (run row21995Orientation.signs 18 0x74507385978370537532738575327385753254b1b4603210738598b3b351b05121505310)) = box21995_5_gram53_run0 := by decide +kernel

private theorem box21995_5_gram53_run : box21995_5_gram51_right.bind (run row21995Orientation.signs 18 0x74507385978370537532738575327385753254b1b4603210738598b3b351b05121505310) = box21995_5_gram53_run0 :=
  box21995_5_gram53_run0_eq

private def box21995_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram53_run0 0 0 1 11 (94960812876795) false).map Grid.toRows)
private def box21995_5_gram53_left : Option (Grid 12) := box21995_5_gram53_leftRows.map Grid.ofRows
private theorem box21995_5_gram53_left_eq : splitChild? row21995Orientation.signs box21995_5_gram53_run0 0 0 1 11 (94960812876795) false = box21995_5_gram53_left := by decide +kernel

private def box21995_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram53_run0 0 0 1 11 (94960812876795) true).map Grid.toRows)
private def box21995_5_gram53_right : Option (Grid 12) := box21995_5_gram53_rightRows.map Grid.ofRows
private theorem box21995_5_gram53_right_eq : splitChild? row21995Orientation.signs box21995_5_gram53_run0 0 0 1 11 (94960812876795) true = box21995_5_gram53_right := by decide +kernel

private def box21995_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram53_left.bind (run row21995Orientation.signs 32 0x875484b174b154b1b781b471b4518451b7415431b46074bab4a78475719497b343729762b7327532713276b185b1b7815481745140515431423192b091b061b0b690b460946074ba738584754375719497b3908381539762b732753285b174b154b142b1b781405176b0b460946074ba97b884a7738598b3815371538053b73275327132703274b154b1b781405192b091b0b690b460b31074ba7385b7327532713285b154b1b251b051))).map Grid.toRows)
private def box21995_5_gram54_run0 : Option (Grid 12) := box21995_5_gram54_run0Rows.map Grid.ofRows
private theorem box21995_5_gram54_run0_eq : (box21995_5_gram53_left.bind (run row21995Orientation.signs 32 0x875484b174b154b1b781b471b4518451b7415431b46074bab4a78475719497b343729762b7327532713276b185b1b7815481745140515431423192b091b061b0b690b460946074ba738584754375719497b3908381539762b732753285b174b154b142b1b781405176b0b460946074ba97b884a7738598b3815371538053b73275327132703274b154b1b781405192b091b0b690b460b31074ba7385b7327532713285b154b1b251b051)) = box21995_5_gram54_run0 := by decide +kernel

private def box21995_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram54_run0.bind (run row21995Orientation.signs 32 0x875484b174b154b1b781b471b4518451b7415431b46074bab4a78475719497b343729762b7327532713276b185b1b7815481745140515431423192b091b061b0b690b460946074ba738584754375719497b3908381539762b732753285b174b154b142b1b781405176b0))).map Grid.toRows)
private def box21995_5_gram54_run32 : Option (Grid 12) := box21995_5_gram54_run32Rows.map Grid.ofRows
private theorem box21995_5_gram54_run32_eq : (box21995_5_gram54_run0.bind (run row21995Orientation.signs 32 0x875484b174b154b1b781b471b4518451b7415431b46074bab4a78475719497b343729762b7327532713276b185b1b7815481745140515431423192b091b061b0b690b460946074ba738584754375719497b3908381539762b732753285b174b154b142b1b781405176b0)) = box21995_5_gram54_run32 := by decide +kernel

private def box21995_5_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram54_run32.bind (run row21995Orientation.signs 21 0x875484b174b154b1b781b471b4518451b7415431b46074bab4a78475719497b343729762b73275327132))).map Grid.toRows)
private def box21995_5_gram54_run64 : Option (Grid 12) := box21995_5_gram54_run64Rows.map Grid.ofRows
private theorem box21995_5_gram54_run64_eq : (box21995_5_gram54_run32.bind (run row21995Orientation.signs 21 0x875484b174b154b1b781b471b4518451b7415431b46074bab4a78475719497b343729762b73275327132)) = box21995_5_gram54_run64 := by decide +kernel

private theorem box21995_5_gram54_run : box21995_5_gram53_left.bind (run row21995Orientation.signs 85 0x875484b174b154b1b781b471b4518451b7415431b46074bab4a78475719497b343729762b7327532713276b185b1b7815481745140515431423192b091b061b0b690b460946074ba738584754375719497b3908381539762b732753285b174b154b142b1b781405176b0b460946074ba97b884a7738598b3815371538053b73275327132703274b154b1b781405192b091b0b690b460b31074ba7385b7327532713285b154b1b251b051) = box21995_5_gram54_run64 :=
  run_from_eq row21995Orientation.signs 32 53 0x875484b174b154b1b781b471b4518451b7415431b46074bab4a78475719497b343729762b7327532713276b185b1b7815481745140515431423192b091b061b0b690b460946074ba738584754375719497b3908381539762b732753285b174b154b142b1b781405176b0b460946074ba97b884a7738598b3815371538053b73275327132703274b154b1b781405192b091b0b690b460b31074ba7385b7327532713285b154b1b251b051 box21995_5_gram54_run0_eq (run_from_eq row21995Orientation.signs 32 21 0x875484b174b154b1b781b471b4518451b7415431b46074bab4a78475719497b343729762b7327532713276b185b1b7815481745140515431423192b091b061b0b690b460946074ba738584754375719497b3908381539762b732753285b174b154b142b1b781405176b0 box21995_5_gram54_run32_eq (box21995_5_gram54_run64_eq))

def box21995_5_gram54 : Tree 12 := .close 85 0x875484b174b154b1b781b471b4518451b7415431b46074bab4a78475719497b343729762b7327532713276b185b1b7815481745140515431423192b091b061b0b690b460946074ba738584754375719497b3908381539762b732753285b174b154b142b1b781405176b0b460946074ba97b884a7738598b3815371538053b73275327132703274b154b1b781405192b091b0b690b460b31074ba7385b7327532713285b154b1b251b051
private theorem box21995_5_gram54_checked : box21995_5_gram54.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram53_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram54_run (by decide +kernel)

private def box21995_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram53_right.bind (run row21995Orientation.signs 32 0x74b0b470b74074bab4a7748584757054b7815471845174514051b7415431b46074ba4375719497b3b73275327132703274b154b1b781978191b0b690b460b7208410b31074ba738571538053b7327532713285b1b351b251b051))).map Grid.toRows)
private def box21995_5_gram55_run0 : Option (Grid 12) := box21995_5_gram55_run0Rows.map Grid.ofRows
private theorem box21995_5_gram55_run0_eq : (box21995_5_gram53_right.bind (run row21995Orientation.signs 32 0x74b0b470b74074bab4a7748584757054b7815471845174514051b7415431b46074ba4375719497b3b73275327132703274b154b1b781978191b0b690b460b7208410b31074ba738571538053b7327532713285b1b351b251b051)) = box21995_5_gram55_run0 := by decide +kernel

private def box21995_5_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram55_run0.bind (run row21995Orientation.signs 13 0x74b0b470b74074bab4a7748584757054b7815471845174514051))).map Grid.toRows)
private def box21995_5_gram55_run32 : Option (Grid 12) := box21995_5_gram55_run32Rows.map Grid.ofRows
private theorem box21995_5_gram55_run32_eq : (box21995_5_gram55_run0.bind (run row21995Orientation.signs 13 0x74b0b470b74074bab4a7748584757054b7815471845174514051)) = box21995_5_gram55_run32 := by decide +kernel

private theorem box21995_5_gram55_run : box21995_5_gram53_right.bind (run row21995Orientation.signs 45 0x74b0b470b74074bab4a7748584757054b7815471845174514051b7415431b46074ba4375719497b3b73275327132703274b154b1b781978191b0b690b460b7208410b31074ba738571538053b7327532713285b1b351b251b051) = box21995_5_gram55_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x74b0b470b74074bab4a7748584757054b7815471845174514051b7415431b46074ba4375719497b3b73275327132703274b154b1b781978191b0b690b460b7208410b31074ba738571538053b7327532713285b1b351b251b051 box21995_5_gram55_run0_eq (box21995_5_gram55_run32_eq)

def box21995_5_gram55 : Tree 12 := .close 45 0x74b0b470b74074bab4a7748584757054b7815471845174514051b7415431b46074ba4375719497b3b73275327132703274b154b1b781978191b0b690b460b7208410b31074ba738571538053b7327532713285b1b351b251b051
private theorem box21995_5_gram55_checked : box21995_5_gram55.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram53_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram55_run (by decide +kernel)

def box21995_5_gram53 : Tree 12 := .split 18 0x74507385978370537532738575327385753254b1b4603210738598b3b351b05121505310 1 11 (94960812876795) box21995_5_gram54 box21995_5_gram55
private theorem box21995_5_gram53_checked : box21995_5_gram53.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram51_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram53_run box21995_5_gram53_left_eq box21995_5_gram53_right_eq box21995_5_gram54_checked box21995_5_gram55_checked

def box21995_5_gram51 : Tree 12 := .split 8 0x7385753273857532b6907385b0513210 0 5 (173705417565943) box21995_5_gram52 box21995_5_gram53
private theorem box21995_5_gram51_checked : box21995_5_gram51.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram51_run box21995_5_gram51_left_eq box21995_5_gram51_right_eq box21995_5_gram52_checked box21995_5_gram53_checked

private def box21995_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram50_right.bind (run row21995Orientation.signs 17 0x7385753273857532738575327385753273857532b46073857532b6907385b0513210))).map Grid.toRows)
private def box21995_5_gram56_run0 : Option (Grid 12) := box21995_5_gram56_run0Rows.map Grid.ofRows
private theorem box21995_5_gram56_run0_eq : (box21995_5_gram50_right.bind (run row21995Orientation.signs 17 0x7385753273857532738575327385753273857532b46073857532b6907385b0513210)) = box21995_5_gram56_run0 := by decide +kernel

private theorem box21995_5_gram56_run : box21995_5_gram50_right.bind (run row21995Orientation.signs 17 0x7385753273857532738575327385753273857532b46073857532b6907385b0513210) = box21995_5_gram56_run0 :=
  box21995_5_gram56_run0_eq

private def box21995_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram56_run0 0 0 0 5 (173705417565943) false).map Grid.toRows)
private def box21995_5_gram56_left : Option (Grid 12) := box21995_5_gram56_leftRows.map Grid.ofRows
private theorem box21995_5_gram56_left_eq : splitChild? row21995Orientation.signs box21995_5_gram56_run0 0 0 0 5 (173705417565943) false = box21995_5_gram56_left := by decide +kernel

private def box21995_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram56_run0 0 0 0 5 (173705417565943) true).map Grid.toRows)
private def box21995_5_gram56_right : Option (Grid 12) := box21995_5_gram56_rightRows.map Grid.ofRows
private theorem box21995_5_gram56_right_eq : splitChild? row21995Orientation.signs box21995_5_gram56_run0 0 0 0 5 (173705417565943) true = box21995_5_gram56_right := by decide +kernel

private def box21995_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram56_left.bind (run row21995Orientation.signs 32 0xb470b74074bab4a7b7a47054b453745375327032547143717451b741b321b4602130321074ba738543757194b7327532713254b19781b25191b0b69021307120321074ba97b8738598b3815371537053b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram57_run0 : Option (Grid 12) := box21995_5_gram57_run0Rows.map Grid.ofRows
private theorem box21995_5_gram57_run0_eq : (box21995_5_gram56_left.bind (run row21995Orientation.signs 32 0xb470b74074bab4a7b7a47054b453745375327032547143717451b741b321b4602130321074ba738543757194b7327532713254b19781b25191b0b69021307120321074ba97b8738598b3815371537053b7327532b351b251b051325021505310)) = box21995_5_gram57_run0 := by decide +kernel

private def box21995_5_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram57_run0.bind (run row21995Orientation.signs 16 0xb470b74074bab4a7b7a47054b453745375327032547143717451b741b321b460))).map Grid.toRows)
private def box21995_5_gram57_run32 : Option (Grid 12) := box21995_5_gram57_run32Rows.map Grid.ofRows
private theorem box21995_5_gram57_run32_eq : (box21995_5_gram57_run0.bind (run row21995Orientation.signs 16 0xb470b74074bab4a7b7a47054b453745375327032547143717451b741b321b460)) = box21995_5_gram57_run32 := by decide +kernel

private theorem box21995_5_gram57_run : box21995_5_gram56_left.bind (run row21995Orientation.signs 48 0xb470b74074bab4a7b7a47054b453745375327032547143717451b741b321b4602130321074ba738543757194b7327532713254b19781b25191b0b69021307120321074ba97b8738598b3815371537053b7327532b351b251b051325021505310) = box21995_5_gram57_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xb470b74074bab4a7b7a47054b453745375327032547143717451b741b321b4602130321074ba738543757194b7327532713254b19781b25191b0b69021307120321074ba97b8738598b3815371537053b7327532b351b251b051325021505310 box21995_5_gram57_run0_eq (box21995_5_gram57_run32_eq)

def box21995_5_gram57 : Tree 12 := .close 48 0xb470b74074bab4a7b7a47054b453745375327032547143717451b741b321b4602130321074ba738543757194b7327532713254b19781b25191b0b69021307120321074ba97b8738598b3815371537053b7327532b351b251b051325021505310
private theorem box21995_5_gram57_checked : box21995_5_gram57.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram56_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram57_run (by decide +kernel)

private def box21995_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram56_right.bind (run row21995Orientation.signs 32 0x974194b074ba71ba97b8b4a7a1b474b1b781b451b74174bab7a471947453713297815471b751b4517385719474537532713297815471543174ba738543757194b732753271327491978174ba97b873857153b7327532713254b191b0b460b7203210738598b37532b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram58_run0 : Option (Grid 12) := box21995_5_gram58_run0Rows.map Grid.ofRows
private theorem box21995_5_gram58_run0_eq : (box21995_5_gram56_right.bind (run row21995Orientation.signs 32 0x974194b074ba71ba97b8b4a7a1b474b1b781b451b74174bab7a471947453713297815471b751b4517385719474537532713297815471543174ba738543757194b732753271327491978174ba97b873857153b7327532713254b191b0b460b7203210738598b37532b351b251b051325021505310)) = box21995_5_gram58_run0 := by decide +kernel

private def box21995_5_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram58_run0.bind (run row21995Orientation.signs 26 0x974194b074ba71ba97b8b4a7a1b474b1b781b451b74174bab7a471947453713297815471b751b451738571947453753271329781))).map Grid.toRows)
private def box21995_5_gram58_run32 : Option (Grid 12) := box21995_5_gram58_run32Rows.map Grid.ofRows
private theorem box21995_5_gram58_run32_eq : (box21995_5_gram58_run0.bind (run row21995Orientation.signs 26 0x974194b074ba71ba97b8b4a7a1b474b1b781b451b74174bab7a471947453713297815471b751b451738571947453753271329781)) = box21995_5_gram58_run32 := by decide +kernel

private theorem box21995_5_gram58_run : box21995_5_gram56_right.bind (run row21995Orientation.signs 58 0x974194b074ba71ba97b8b4a7a1b474b1b781b451b74174bab7a471947453713297815471b751b4517385719474537532713297815471543174ba738543757194b732753271327491978174ba97b873857153b7327532713254b191b0b460b7203210738598b37532b351b251b051325021505310) = box21995_5_gram58_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0x974194b074ba71ba97b8b4a7a1b474b1b781b451b74174bab7a471947453713297815471b751b4517385719474537532713297815471543174ba738543757194b732753271327491978174ba97b873857153b7327532713254b191b0b460b7203210738598b37532b351b251b051325021505310 box21995_5_gram58_run0_eq (box21995_5_gram58_run32_eq)

def box21995_5_gram58 : Tree 12 := .close 58 0x974194b074ba71ba97b8b4a7a1b474b1b781b451b74174bab7a471947453713297815471b751b4517385719474537532713297815471543174ba738543757194b732753271327491978174ba97b873857153b7327532713254b191b0b460b7203210738598b37532b351b251b051325021505310
private theorem box21995_5_gram58_checked : box21995_5_gram58.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram56_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram58_run (by decide +kernel)

def box21995_5_gram56 : Tree 12 := .split 17 0x7385753273857532738575327385753273857532b46073857532b6907385b0513210 0 5 (173705417565943) box21995_5_gram57 box21995_5_gram58
private theorem box21995_5_gram56_checked : box21995_5_gram56.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram56_run box21995_5_gram56_left_eq box21995_5_gram56_right_eq box21995_5_gram57_checked box21995_5_gram58_checked

def box21995_5_gram50 : Tree 12 := .split 2 0x21505310 1 11 (100805217387496) box21995_5_gram51 box21995_5_gram56
theorem box21995_5_gram50_checked : box21995_5_gram50.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram50_run box21995_5_gram50_left_eq box21995_5_gram50_right_eq box21995_5_gram51_checked box21995_5_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
