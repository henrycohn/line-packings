module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11395 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11395_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11395Pattern row11395Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11395_2_start : Option (Grid 12) := box11395_2_startRows.map Grid.ofRows
private theorem box11395_2_start_eq : (some (angleStart row11395Pattern row11395Cuts (204526754952379, 204896190859312))) = box11395_2_start := by decide +kernel

private def box11395_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_start.bind (run row11395Orientation.signs 7 0x403132704381a184425381436372))).map Grid.toRows)
private def box11395_2_gram0_run0 : Option (Grid 12) := box11395_2_gram0_run0Rows.map Grid.ofRows
private theorem box11395_2_gram0_run0_eq : (box11395_2_start.bind (run row11395Orientation.signs 7 0x403132704381a184425381436372)) = box11395_2_gram0_run0 := by decide +kernel

private theorem box11395_2_gram0_run : box11395_2_start.bind (run row11395Orientation.signs 7 0x403132704381a184425381436372) = box11395_2_gram0_run0 :=
  box11395_2_gram0_run0_eq

private def box11395_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram0_run0 0 0 3 6 (50210988201028) false).map Grid.toRows)
private def box11395_2_gram0_left : Option (Grid 12) := box11395_2_gram0_leftRows.map Grid.ofRows
private theorem box11395_2_gram0_left_eq : splitChild? row11395Orientation.signs box11395_2_gram0_run0 0 0 3 6 (50210988201028) false = box11395_2_gram0_left := by decide +kernel

private def box11395_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram0_run0 0 0 3 6 (50210988201028) true).map Grid.toRows)
private def box11395_2_gram0_right : Option (Grid 12) := box11395_2_gram0_rightRows.map Grid.ofRows
private theorem box11395_2_gram0_right_eq : splitChild? row11395Orientation.signs box11395_2_gram0_run0 0 0 3 6 (50210988201028) true = box11395_2_gram0_right := by decide +kernel

private theorem box11395_2_gram1_run : box11395_2_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_2_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_2_gram0_left

private def box11395_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram0_left 0 0 3 6 (-27131613128114) false).map Grid.toRows)
private def box11395_2_gram1_left : Option (Grid 12) := box11395_2_gram1_leftRows.map Grid.ofRows
private theorem box11395_2_gram1_left_eq : splitChild? row11395Orientation.signs box11395_2_gram0_left 0 0 3 6 (-27131613128114) false = box11395_2_gram1_left := by decide +kernel

private def box11395_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram0_left 0 0 3 6 (-27131613128114) true).map Grid.toRows)
private def box11395_2_gram1_right : Option (Grid 12) := box11395_2_gram1_rightRows.map Grid.ofRows
private theorem box11395_2_gram1_right_eq : splitChild? row11395Orientation.signs box11395_2_gram0_left 0 0 3 6 (-27131613128114) true = box11395_2_gram1_right := by decide +kernel

private def box11395_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram1_left.bind (run row11395Orientation.signs 32 0x319493649164915451636453653261323261632143212130321096b893a861a721a7a27663a57285a58386537653825342536372a1728652653271326132a27143212130321021a7a27663a57285a365a583657376538253a582a3726372a17261726452653271322130321021a7a27672858253a2712130321021a7a27682737653a1726532a2712130321021a7a27676536532a2712130321021a7a276765365322130321021a7a2767653a1726532a27161302130a27632767653))).map Grid.toRows)
private def box11395_2_gram2_run0 : Option (Grid 12) := box11395_2_gram2_run0Rows.map Grid.ofRows
private theorem box11395_2_gram2_run0_eq : (box11395_2_gram1_left.bind (run row11395Orientation.signs 32 0x319493649164915451636453653261323261632143212130321096b893a861a721a7a27663a57285a58386537653825342536372a1728652653271326132a27143212130321021a7a27663a57285a365a583657376538253a582a3726372a17261726452653271322130321021a7a27672858253a2712130321021a7a27682737653a1726532a2712130321021a7a27676536532a2712130321021a7a276765365322130321021a7a2767653a1726532a27161302130a27632767653)) = box11395_2_gram2_run0 := by decide +kernel

private def box11395_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram2_run0.bind (run row11395Orientation.signs 32 0x319493649164915451636453653261323261632143212130321096b893a861a721a7a27663a57285a58386537653825342536372a1728652653271326132a27143212130321021a7a27663a57285a365a583657376538253a582a3726372a17261726452653271322130321021a7a27672858253a2712130321021a7))).map Grid.toRows)
private def box11395_2_gram2_run32 : Option (Grid 12) := box11395_2_gram2_run32Rows.map Grid.ofRows
private theorem box11395_2_gram2_run32_eq : (box11395_2_gram2_run0.bind (run row11395Orientation.signs 32 0x319493649164915451636453653261323261632143212130321096b893a861a721a7a27663a57285a58386537653825342536372a1728652653271326132a27143212130321021a7a27663a57285a365a583657376538253a582a3726372a17261726452653271322130321021a7a27672858253a2712130321021a7)) = box11395_2_gram2_run32 := by decide +kernel

private def box11395_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram2_run32.bind (run row11395Orientation.signs 30 0x319493649164915451636453653261323261632143212130321096b893a861a721a7a27663a57285a58386537653825342536372a172865265327132))).map Grid.toRows)
private def box11395_2_gram2_run64 : Option (Grid 12) := box11395_2_gram2_run64Rows.map Grid.ofRows
private theorem box11395_2_gram2_run64_eq : (box11395_2_gram2_run32.bind (run row11395Orientation.signs 30 0x319493649164915451636453653261323261632143212130321096b893a861a721a7a27663a57285a58386537653825342536372a172865265327132)) = box11395_2_gram2_run64 := by decide +kernel

private theorem box11395_2_gram2_run : box11395_2_gram1_left.bind (run row11395Orientation.signs 94 0x319493649164915451636453653261323261632143212130321096b893a861a721a7a27663a57285a58386537653825342536372a1728652653271326132a27143212130321021a7a27663a57285a365a583657376538253a582a3726372a17261726452653271322130321021a7a27672858253a2712130321021a7a27682737653a1726532a2712130321021a7a27676536532a2712130321021a7a276765365322130321021a7a2767653a1726532a27161302130a27632767653) = box11395_2_gram2_run64 :=
  run_from_eq row11395Orientation.signs 32 62 0x319493649164915451636453653261323261632143212130321096b893a861a721a7a27663a57285a58386537653825342536372a1728652653271326132a27143212130321021a7a27663a57285a365a583657376538253a582a3726372a17261726452653271322130321021a7a27672858253a2712130321021a7a27682737653a1726532a2712130321021a7a27676536532a2712130321021a7a276765365322130321021a7a2767653a1726532a27161302130a27632767653 box11395_2_gram2_run0_eq (run_from_eq row11395Orientation.signs 32 30 0x319493649164915451636453653261323261632143212130321096b893a861a721a7a27663a57285a58386537653825342536372a1728652653271326132a27143212130321021a7a27663a57285a365a583657376538253a582a3726372a17261726452653271322130321021a7a27672858253a2712130321021a7 box11395_2_gram2_run32_eq (box11395_2_gram2_run64_eq))

def box11395_2_gram2 : Tree 12 := .close 94 0x319493649164915451636453653261323261632143212130321096b893a861a721a7a27663a57285a58386537653825342536372a1728652653271326132a27143212130321021a7a27663a57285a365a583657376538253a582a3726372a17261726452653271322130321021a7a27672858253a2712130321021a7a27682737653a1726532a2712130321021a7a27676536532a2712130321021a7a276765365322130321021a7a2767653a1726532a27161302130a27632767653
private theorem box11395_2_gram2_checked : box11395_2_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box11395_2_gram2_run (by decide +kernel)

private theorem box11395_2_gram3_run : box11395_2_gram1_right.bind (run row11395Orientation.signs 0 0x0) = box11395_2_gram1_right :=
  run_from_zero row11395Orientation.signs 0 box11395_2_gram1_right

private def box11395_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram1_right 0 0 2 3 (78171966454657) false).map Grid.toRows)
private def box11395_2_gram3_left : Option (Grid 12) := box11395_2_gram3_leftRows.map Grid.ofRows
private theorem box11395_2_gram3_left_eq : splitChild? row11395Orientation.signs box11395_2_gram1_right 0 0 2 3 (78171966454657) false = box11395_2_gram3_left := by decide +kernel

private def box11395_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram1_right 0 0 2 3 (78171966454657) true).map Grid.toRows)
private def box11395_2_gram3_right : Option (Grid 12) := box11395_2_gram3_rightRows.map Grid.ofRows
private theorem box11395_2_gram3_right_eq : splitChild? row11395Orientation.signs box11395_2_gram1_right 0 0 2 3 (78171966454657) true = box11395_2_gram3_right := by decide +kernel

private def box11395_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram3_left.bind (run row11395Orientation.signs 3 0x728582538273))).map Grid.toRows)
private def box11395_2_gram4_run0 : Option (Grid 12) := box11395_2_gram4_run0Rows.map Grid.ofRows
private theorem box11395_2_gram4_run0_eq : (box11395_2_gram3_left.bind (run row11395Orientation.signs 3 0x728582538273)) = box11395_2_gram4_run0 := by decide +kernel

private theorem box11395_2_gram4_run : box11395_2_gram3_left.bind (run row11395Orientation.signs 3 0x728582538273) = box11395_2_gram4_run0 :=
  box11395_2_gram4_run0_eq

private def box11395_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram4_run0 0 0 3 6 (11539687536457) false).map Grid.toRows)
private def box11395_2_gram4_left : Option (Grid 12) := box11395_2_gram4_leftRows.map Grid.ofRows
private theorem box11395_2_gram4_left_eq : splitChild? row11395Orientation.signs box11395_2_gram4_run0 0 0 3 6 (11539687536457) false = box11395_2_gram4_left := by decide +kernel

private def box11395_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram4_run0 0 0 3 6 (11539687536457) true).map Grid.toRows)
private def box11395_2_gram4_right : Option (Grid 12) := box11395_2_gram4_rightRows.map Grid.ofRows
private theorem box11395_2_gram4_right_eq : splitChild? row11395Orientation.signs box11395_2_gram4_run0 0 0 3 6 (11539687536457) true = box11395_2_gram4_right := by decide +kernel

private theorem box11395_2_gram5_run : box11395_2_gram4_left.bind (run row11395Orientation.signs 0 0x0) = box11395_2_gram4_left :=
  run_from_zero row11395Orientation.signs 0 box11395_2_gram4_left

private def box11395_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram4_left 0 0 2 3 (46962748189271) false).map Grid.toRows)
private def box11395_2_gram5_left : Option (Grid 12) := box11395_2_gram5_leftRows.map Grid.ofRows
private theorem box11395_2_gram5_left_eq : splitChild? row11395Orientation.signs box11395_2_gram4_left 0 0 2 3 (46962748189271) false = box11395_2_gram5_left := by decide +kernel

private def box11395_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram4_left 0 0 2 3 (46962748189271) true).map Grid.toRows)
private def box11395_2_gram5_right : Option (Grid 12) := box11395_2_gram5_rightRows.map Grid.ofRows
private theorem box11395_2_gram5_right_eq : splitChild? row11395Orientation.signs box11395_2_gram4_left 0 0 2 3 (46962748189271) true = box11395_2_gram5_right := by decide +kernel

private def box11395_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram5_left.bind (run row11395Orientation.signs 32 0x21b7b154b563b263b3727132b480b4a921a75187a475a583b263b0638143ba72b3724381a27174808170a365a583b173b2638143b372a17271327032b276a2767285a365a583a57376538253a362653251326032a2712130))).map Grid.toRows)
private def box11395_2_gram6_run0 : Option (Grid 12) := box11395_2_gram6_run0Rows.map Grid.ofRows
private theorem box11395_2_gram6_run0_eq : (box11395_2_gram5_left.bind (run row11395Orientation.signs 32 0x21b7b154b563b263b3727132b480b4a921a75187a475a583b263b0638143ba72b3724381a27174808170a365a583b173b2638143b372a17271327032b276a2767285a365a583a57376538253a362653251326032a2712130)) = box11395_2_gram6_run0 := by decide +kernel

private def box11395_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram6_run0.bind (run row11395Orientation.signs 12 0x21b7b154b563b263b3727132b480b4a921a75187a475a583))).map Grid.toRows)
private def box11395_2_gram6_run32 : Option (Grid 12) := box11395_2_gram6_run32Rows.map Grid.ofRows
private theorem box11395_2_gram6_run32_eq : (box11395_2_gram6_run0.bind (run row11395Orientation.signs 12 0x21b7b154b563b263b3727132b480b4a921a75187a475a583)) = box11395_2_gram6_run32 := by decide +kernel

private theorem box11395_2_gram6_run : box11395_2_gram5_left.bind (run row11395Orientation.signs 44 0x21b7b154b563b263b3727132b480b4a921a75187a475a583b263b0638143ba72b3724381a27174808170a365a583b173b2638143b372a17271327032b276a2767285a365a583a57376538253a362653251326032a2712130) = box11395_2_gram6_run32 :=
  run_from_eq row11395Orientation.signs 32 12 0x21b7b154b563b263b3727132b480b4a921a75187a475a583b263b0638143ba72b3724381a27174808170a365a583b173b2638143b372a17271327032b276a2767285a365a583a57376538253a362653251326032a2712130 box11395_2_gram6_run0_eq (box11395_2_gram6_run32_eq)

def box11395_2_gram6 : Tree 12 := .close 44 0x21b7b154b563b263b3727132b480b4a921a75187a475a583b263b0638143ba72b3724381a27174808170a365a583b173b2638143b372a17271327032b276a2767285a365a583a57376538253a362653251326032a2712130
private theorem box11395_2_gram6_checked : box11395_2_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box11395_2_gram6_run (by decide +kernel)

private def box11395_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_2_gram7_run0 : Option (Grid 12) := box11395_2_gram7_run0Rows.map Grid.ofRows
private theorem box11395_2_gram7_run0_eq : (box11395_2_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_2_gram7_run0 := by decide +kernel

private theorem box11395_2_gram7_run : box11395_2_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_2_gram7_run0 :=
  box11395_2_gram7_run0_eq

def box11395_2_gram7 : Tree 12 := .close 3 0x304140212130
private theorem box11395_2_gram7_checked : box11395_2_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box11395_2_gram7_run (by decide +kernel)

def box11395_2_gram5 : Tree 12 := .split 0 0x0 2 3 (46962748189271) box11395_2_gram6 box11395_2_gram7
private theorem box11395_2_gram5_checked : box11395_2_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box11395_2_gram5_run box11395_2_gram5_left_eq box11395_2_gram5_right_eq box11395_2_gram6_checked box11395_2_gram7_checked

private def box11395_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram4_right.bind (run row11395Orientation.signs 3 0xb27676536532))).map Grid.toRows)
private def box11395_2_gram8_run0 : Option (Grid 12) := box11395_2_gram8_run0Rows.map Grid.ofRows
private theorem box11395_2_gram8_run0_eq : (box11395_2_gram4_right.bind (run row11395Orientation.signs 3 0xb27676536532)) = box11395_2_gram8_run0 := by decide +kernel

private theorem box11395_2_gram8_run : box11395_2_gram4_right.bind (run row11395Orientation.signs 3 0xb27676536532) = box11395_2_gram8_run0 :=
  box11395_2_gram8_run0_eq

private def box11395_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram8_run0 0 0 2 3 (46962748189271) false).map Grid.toRows)
private def box11395_2_gram8_left : Option (Grid 12) := box11395_2_gram8_leftRows.map Grid.ofRows
private theorem box11395_2_gram8_left_eq : splitChild? row11395Orientation.signs box11395_2_gram8_run0 0 0 2 3 (46962748189271) false = box11395_2_gram8_left := by decide +kernel

private def box11395_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram8_run0 0 0 2 3 (46962748189271) true).map Grid.toRows)
private def box11395_2_gram8_right : Option (Grid 12) := box11395_2_gram8_rightRows.map Grid.ofRows
private theorem box11395_2_gram8_right_eq : splitChild? row11395Orientation.signs box11395_2_gram8_run0 0 0 2 3 (46962748189271) true = box11395_2_gram8_right := by decide +kernel

private def box11395_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram8_left.bind (run row11395Orientation.signs 14 0x304143b840b8b372b072b480b263b372b07270327285b2638253b372))).map Grid.toRows)
private def box11395_2_gram9_run0 : Option (Grid 12) := box11395_2_gram9_run0Rows.map Grid.ofRows
private theorem box11395_2_gram9_run0_eq : (box11395_2_gram8_left.bind (run row11395Orientation.signs 14 0x304143b840b8b372b072b480b263b372b07270327285b2638253b372)) = box11395_2_gram9_run0 := by decide +kernel

private theorem box11395_2_gram9_run : box11395_2_gram8_left.bind (run row11395Orientation.signs 14 0x304143b840b8b372b072b480b263b372b07270327285b2638253b372) = box11395_2_gram9_run0 :=
  box11395_2_gram9_run0_eq

def box11395_2_gram9 : Tree 12 := .close 14 0x304143b840b8b372b072b480b263b372b07270327285b2638253b372
private theorem box11395_2_gram9_checked : box11395_2_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box11395_2_gram9_run (by decide +kernel)

private def box11395_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram8_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_2_gram10_run0 : Option (Grid 12) := box11395_2_gram10_run0Rows.map Grid.ofRows
private theorem box11395_2_gram10_run0_eq : (box11395_2_gram8_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_2_gram10_run0 := by decide +kernel

private theorem box11395_2_gram10_run : box11395_2_gram8_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_2_gram10_run0 :=
  box11395_2_gram10_run0_eq

def box11395_2_gram10 : Tree 12 := .close 3 0x304140212130
private theorem box11395_2_gram10_checked : box11395_2_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box11395_2_gram10_run (by decide +kernel)

def box11395_2_gram8 : Tree 12 := .split 3 0xb27676536532 2 3 (46962748189271) box11395_2_gram9 box11395_2_gram10
private theorem box11395_2_gram8_checked : box11395_2_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box11395_2_gram8_run box11395_2_gram8_left_eq box11395_2_gram8_right_eq box11395_2_gram9_checked box11395_2_gram10_checked

def box11395_2_gram4 : Tree 12 := .split 3 0x728582538273 3 6 (11539687536457) box11395_2_gram5 box11395_2_gram8
private theorem box11395_2_gram4_checked : box11395_2_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box11395_2_gram4_run box11395_2_gram4_left_eq box11395_2_gram4_right_eq box11395_2_gram5_checked box11395_2_gram8_checked

private def box11395_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram3_right.bind (run row11395Orientation.signs 4 0x3041432140212130))).map Grid.toRows)
private def box11395_2_gram11_run0 : Option (Grid 12) := box11395_2_gram11_run0Rows.map Grid.ofRows
private theorem box11395_2_gram11_run0_eq : (box11395_2_gram3_right.bind (run row11395Orientation.signs 4 0x3041432140212130)) = box11395_2_gram11_run0 := by decide +kernel

private theorem box11395_2_gram11_run : box11395_2_gram3_right.bind (run row11395Orientation.signs 4 0x3041432140212130) = box11395_2_gram11_run0 :=
  box11395_2_gram11_run0_eq

def box11395_2_gram11 : Tree 12 := .close 4 0x3041432140212130
private theorem box11395_2_gram11_checked : box11395_2_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box11395_2_gram11_run (by decide +kernel)

def box11395_2_gram3 : Tree 12 := .split 0 0x0 2 3 (78171966454657) box11395_2_gram4 box11395_2_gram11
private theorem box11395_2_gram3_checked : box11395_2_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_2_gram3_run box11395_2_gram3_left_eq box11395_2_gram3_right_eq box11395_2_gram4_checked box11395_2_gram11_checked

def box11395_2_gram1 : Tree 12 := .split 0 0x0 3 6 (-27131613128114) box11395_2_gram2 box11395_2_gram3
private theorem box11395_2_gram1_checked : box11395_2_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_2_gram1_run box11395_2_gram1_left_eq box11395_2_gram1_right_eq box11395_2_gram2_checked box11395_2_gram3_checked

private theorem box11395_2_gram12_run : box11395_2_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_2_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_2_gram0_right

private def box11395_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram0_right 0 0 3 6 (127553589530170) false).map Grid.toRows)
private def box11395_2_gram12_left : Option (Grid 12) := box11395_2_gram12_leftRows.map Grid.ofRows
private theorem box11395_2_gram12_left_eq : splitChild? row11395Orientation.signs box11395_2_gram0_right 0 0 3 6 (127553589530170) false = box11395_2_gram12_left := by decide +kernel

private def box11395_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram0_right 0 0 3 6 (127553589530170) true).map Grid.toRows)
private def box11395_2_gram12_right : Option (Grid 12) := box11395_2_gram12_rightRows.map Grid.ofRows
private theorem box11395_2_gram12_right_eq : splitChild? row11395Orientation.signs box11395_2_gram0_right 0 0 3 6 (127553589530170) true = box11395_2_gram12_right := by decide +kernel

private theorem box11395_2_gram13_run : box11395_2_gram12_left.bind (run row11395Orientation.signs 0 0x0) = box11395_2_gram12_left :=
  run_from_zero row11395Orientation.signs 0 box11395_2_gram12_left

private def box11395_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram12_left 0 0 2 3 (78171966454657) false).map Grid.toRows)
private def box11395_2_gram13_left : Option (Grid 12) := box11395_2_gram13_leftRows.map Grid.ofRows
private theorem box11395_2_gram13_left_eq : splitChild? row11395Orientation.signs box11395_2_gram12_left 0 0 2 3 (78171966454657) false = box11395_2_gram13_left := by decide +kernel

private def box11395_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram12_left 0 0 2 3 (78171966454657) true).map Grid.toRows)
private def box11395_2_gram13_right : Option (Grid 12) := box11395_2_gram13_rightRows.map Grid.ofRows
private theorem box11395_2_gram13_right_eq : splitChild? row11395Orientation.signs box11395_2_gram12_left 0 0 2 3 (78171966454657) true = box11395_2_gram13_right := by decide +kernel

private def box11395_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram13_left.bind (run row11395Orientation.signs 5 0x65827285825386738273))).map Grid.toRows)
private def box11395_2_gram14_run0 : Option (Grid 12) := box11395_2_gram14_run0Rows.map Grid.ofRows
private theorem box11395_2_gram14_run0_eq : (box11395_2_gram13_left.bind (run row11395Orientation.signs 5 0x65827285825386738273)) = box11395_2_gram14_run0 := by decide +kernel

private theorem box11395_2_gram14_run : box11395_2_gram13_left.bind (run row11395Orientation.signs 5 0x65827285825386738273) = box11395_2_gram14_run0 :=
  box11395_2_gram14_run0_eq

private def box11395_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram14_run0 0 0 3 6 (88882288865599) false).map Grid.toRows)
private def box11395_2_gram14_left : Option (Grid 12) := box11395_2_gram14_leftRows.map Grid.ofRows
private theorem box11395_2_gram14_left_eq : splitChild? row11395Orientation.signs box11395_2_gram14_run0 0 0 3 6 (88882288865599) false = box11395_2_gram14_left := by decide +kernel

private def box11395_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram14_run0 0 0 3 6 (88882288865599) true).map Grid.toRows)
private def box11395_2_gram14_right : Option (Grid 12) := box11395_2_gram14_rightRows.map Grid.ofRows
private theorem box11395_2_gram14_right_eq : splitChild? row11395Orientation.signs box11395_2_gram14_run0 0 0 3 6 (88882288865599) true = box11395_2_gram14_right := by decide +kernel

private def box11395_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram14_left.bind (run row11395Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b173b263b37676536532))).map Grid.toRows)
private def box11395_2_gram15_run0 : Option (Grid 12) := box11395_2_gram15_run0Rows.map Grid.ofRows
private theorem box11395_2_gram15_run0_eq : (box11395_2_gram14_left.bind (run row11395Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b173b263b37676536532)) = box11395_2_gram15_run0 := by decide +kernel

private theorem box11395_2_gram15_run : box11395_2_gram14_left.bind (run row11395Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b173b263b37676536532) = box11395_2_gram15_run0 :=
  box11395_2_gram15_run0_eq

private def box11395_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram15_run0 0 0 2 3 (46962748189271) false).map Grid.toRows)
private def box11395_2_gram15_left : Option (Grid 12) := box11395_2_gram15_leftRows.map Grid.ofRows
private theorem box11395_2_gram15_left_eq : splitChild? row11395Orientation.signs box11395_2_gram15_run0 0 0 2 3 (46962748189271) false = box11395_2_gram15_left := by decide +kernel

private def box11395_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram15_run0 0 0 2 3 (46962748189271) true).map Grid.toRows)
private def box11395_2_gram15_right : Option (Grid 12) := box11395_2_gram15_rightRows.map Grid.ofRows
private theorem box11395_2_gram15_right_eq : splitChild? row11395Orientation.signs box11395_2_gram15_run0 0 0 2 3 (46962748189271) true = box11395_2_gram15_right := by decide +kernel

private def box11395_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram15_left.bind (run row11395Orientation.signs 32 0xb21021b4b084b15442b380b3b263b4534253b372b072b532b1324031431043b840b8518780b3b2638143b372b0727032b4807285b084b263b0638253b372b0722130))).map Grid.toRows)
private def box11395_2_gram16_run0 : Option (Grid 12) := box11395_2_gram16_run0Rows.map Grid.ofRows
private theorem box11395_2_gram16_run0_eq : (box11395_2_gram15_left.bind (run row11395Orientation.signs 32 0xb21021b4b084b15442b380b3b263b4534253b372b072b532b1324031431043b840b8518780b3b2638143b372b0727032b4807285b084b263b0638253b372b0722130)) = box11395_2_gram16_run0 := by decide +kernel

private def box11395_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram16_run0.bind (run row11395Orientation.signs 1 0xb210))).map Grid.toRows)
private def box11395_2_gram16_run32 : Option (Grid 12) := box11395_2_gram16_run32Rows.map Grid.ofRows
private theorem box11395_2_gram16_run32_eq : (box11395_2_gram16_run0.bind (run row11395Orientation.signs 1 0xb210)) = box11395_2_gram16_run32 := by decide +kernel

private theorem box11395_2_gram16_run : box11395_2_gram15_left.bind (run row11395Orientation.signs 33 0xb21021b4b084b15442b380b3b263b4534253b372b072b532b1324031431043b840b8518780b3b2638143b372b0727032b4807285b084b263b0638253b372b0722130) = box11395_2_gram16_run32 :=
  run_from_eq row11395Orientation.signs 32 1 0xb21021b4b084b15442b380b3b263b4534253b372b072b532b1324031431043b840b8518780b3b2638143b372b0727032b4807285b084b263b0638253b372b0722130 box11395_2_gram16_run0_eq (box11395_2_gram16_run32_eq)

def box11395_2_gram16 : Tree 12 := .close 33 0xb21021b4b084b15442b380b3b263b4534253b372b072b532b1324031431043b840b8518780b3b2638143b372b0727032b4807285b084b263b0638253b372b0722130
private theorem box11395_2_gram16_checked : box11395_2_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box11395_2_gram16_run (by decide +kernel)

private def box11395_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram15_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_2_gram17_run0 : Option (Grid 12) := box11395_2_gram17_run0Rows.map Grid.ofRows
private theorem box11395_2_gram17_run0_eq : (box11395_2_gram15_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_2_gram17_run0 := by decide +kernel

private theorem box11395_2_gram17_run : box11395_2_gram15_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_2_gram17_run0 :=
  box11395_2_gram17_run0_eq

def box11395_2_gram17 : Tree 12 := .close 3 0x304140212130
private theorem box11395_2_gram17_checked : box11395_2_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box11395_2_gram17_run (by decide +kernel)

def box11395_2_gram15 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b173b263b37676536532 2 3 (46962748189271) box11395_2_gram16 box11395_2_gram17
private theorem box11395_2_gram15_checked : box11395_2_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box11395_2_gram15_run box11395_2_gram15_left_eq box11395_2_gram15_right_eq box11395_2_gram16_checked box11395_2_gram17_checked

private def box11395_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram14_right.bind (run row11395Orientation.signs 2 0xb2767632))).map Grid.toRows)
private def box11395_2_gram18_run0 : Option (Grid 12) := box11395_2_gram18_run0Rows.map Grid.ofRows
private theorem box11395_2_gram18_run0_eq : (box11395_2_gram14_right.bind (run row11395Orientation.signs 2 0xb2767632)) = box11395_2_gram18_run0 := by decide +kernel

private theorem box11395_2_gram18_run : box11395_2_gram14_right.bind (run row11395Orientation.signs 2 0xb2767632) = box11395_2_gram18_run0 :=
  box11395_2_gram18_run0_eq

private def box11395_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram18_run0 0 0 2 3 (46962748189271) false).map Grid.toRows)
private def box11395_2_gram18_left : Option (Grid 12) := box11395_2_gram18_leftRows.map Grid.ofRows
private theorem box11395_2_gram18_left_eq : splitChild? row11395Orientation.signs box11395_2_gram18_run0 0 0 2 3 (46962748189271) false = box11395_2_gram18_left := by decide +kernel

private def box11395_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram18_run0 0 0 2 3 (46962748189271) true).map Grid.toRows)
private def box11395_2_gram18_right : Option (Grid 12) := box11395_2_gram18_rightRows.map Grid.ofRows
private theorem box11395_2_gram18_right_eq : splitChild? row11395Orientation.signs box11395_2_gram18_run0 0 0 2 3 (46962748189271) true = box11395_2_gram18_right := by decide +kernel

private def box11395_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram18_left.bind (run row11395Orientation.signs 13 0x32b6b375b573b273b563b372b3627285b2638253b372b3626532))).map Grid.toRows)
private def box11395_2_gram19_run0 : Option (Grid 12) := box11395_2_gram19_run0Rows.map Grid.ofRows
private theorem box11395_2_gram19_run0_eq : (box11395_2_gram18_left.bind (run row11395Orientation.signs 13 0x32b6b375b573b273b563b372b3627285b2638253b372b3626532)) = box11395_2_gram19_run0 := by decide +kernel

private theorem box11395_2_gram19_run : box11395_2_gram18_left.bind (run row11395Orientation.signs 13 0x32b6b375b573b273b563b372b3627285b2638253b372b3626532) = box11395_2_gram19_run0 :=
  box11395_2_gram19_run0_eq

def box11395_2_gram19 : Tree 12 := .close 13 0x32b6b375b573b273b563b372b3627285b2638253b372b3626532
private theorem box11395_2_gram19_checked : box11395_2_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box11395_2_gram19_run (by decide +kernel)

private def box11395_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram18_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_2_gram20_run0 : Option (Grid 12) := box11395_2_gram20_run0Rows.map Grid.ofRows
private theorem box11395_2_gram20_run0_eq : (box11395_2_gram18_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_2_gram20_run0 := by decide +kernel

private theorem box11395_2_gram20_run : box11395_2_gram18_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_2_gram20_run0 :=
  box11395_2_gram20_run0_eq

def box11395_2_gram20 : Tree 12 := .close 3 0x304140212130
private theorem box11395_2_gram20_checked : box11395_2_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box11395_2_gram20_run (by decide +kernel)

def box11395_2_gram18 : Tree 12 := .split 2 0xb2767632 2 3 (46962748189271) box11395_2_gram19 box11395_2_gram20
private theorem box11395_2_gram18_checked : box11395_2_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box11395_2_gram18_run box11395_2_gram18_left_eq box11395_2_gram18_right_eq box11395_2_gram19_checked box11395_2_gram20_checked

def box11395_2_gram14 : Tree 12 := .split 5 0x65827285825386738273 3 6 (88882288865599) box11395_2_gram15 box11395_2_gram18
private theorem box11395_2_gram14_checked : box11395_2_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box11395_2_gram14_run box11395_2_gram14_left_eq box11395_2_gram14_right_eq box11395_2_gram15_checked box11395_2_gram18_checked

private def box11395_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram13_right.bind (run row11395Orientation.signs 4 0x3041432140212130))).map Grid.toRows)
private def box11395_2_gram21_run0 : Option (Grid 12) := box11395_2_gram21_run0Rows.map Grid.ofRows
private theorem box11395_2_gram21_run0_eq : (box11395_2_gram13_right.bind (run row11395Orientation.signs 4 0x3041432140212130)) = box11395_2_gram21_run0 := by decide +kernel

private theorem box11395_2_gram21_run : box11395_2_gram13_right.bind (run row11395Orientation.signs 4 0x3041432140212130) = box11395_2_gram21_run0 :=
  box11395_2_gram21_run0_eq

def box11395_2_gram21 : Tree 12 := .close 4 0x3041432140212130
private theorem box11395_2_gram21_checked : box11395_2_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box11395_2_gram21_run (by decide +kernel)

def box11395_2_gram13 : Tree 12 := .split 0 0x0 2 3 (78171966454657) box11395_2_gram14 box11395_2_gram21
private theorem box11395_2_gram13_checked : box11395_2_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box11395_2_gram13_run box11395_2_gram13_left_eq box11395_2_gram13_right_eq box11395_2_gram14_checked box11395_2_gram21_checked

private def box11395_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram12_right.bind (run row11395Orientation.signs 1 0x6453))).map Grid.toRows)
private def box11395_2_gram22_run0 : Option (Grid 12) := box11395_2_gram22_run0Rows.map Grid.ofRows
private theorem box11395_2_gram22_run0_eq : (box11395_2_gram12_right.bind (run row11395Orientation.signs 1 0x6453)) = box11395_2_gram22_run0 := by decide +kernel

private theorem box11395_2_gram22_run : box11395_2_gram12_right.bind (run row11395Orientation.signs 1 0x6453) = box11395_2_gram22_run0 :=
  box11395_2_gram22_run0_eq

private def box11395_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram22_run0 0 0 2 3 (78171966454657) false).map Grid.toRows)
private def box11395_2_gram22_left : Option (Grid 12) := box11395_2_gram22_leftRows.map Grid.ofRows
private theorem box11395_2_gram22_left_eq : splitChild? row11395Orientation.signs box11395_2_gram22_run0 0 0 2 3 (78171966454657) false = box11395_2_gram22_left := by decide +kernel

private def box11395_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram22_run0 0 0 2 3 (78171966454657) true).map Grid.toRows)
private def box11395_2_gram22_right : Option (Grid 12) := box11395_2_gram22_rightRows.map Grid.ofRows
private theorem box11395_2_gram22_right_eq : splitChild? row11395Orientation.signs box11395_2_gram22_run0 0 0 2 3 (78171966454657) true = box11395_2_gram22_right := by decide +kernel

private def box11395_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram22_left.bind (run row11395Orientation.signs 4 0x7285825382736032))).map Grid.toRows)
private def box11395_2_gram23_run0 : Option (Grid 12) := box11395_2_gram23_run0Rows.map Grid.ofRows
private theorem box11395_2_gram23_run0_eq : (box11395_2_gram22_left.bind (run row11395Orientation.signs 4 0x7285825382736032)) = box11395_2_gram23_run0 := by decide +kernel

private theorem box11395_2_gram23_run : box11395_2_gram22_left.bind (run row11395Orientation.signs 4 0x7285825382736032) = box11395_2_gram23_run0 :=
  box11395_2_gram23_run0_eq

private def box11395_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram23_run0 0 0 3 6 (166224890194741) false).map Grid.toRows)
private def box11395_2_gram23_left : Option (Grid 12) := box11395_2_gram23_leftRows.map Grid.ofRows
private theorem box11395_2_gram23_left_eq : splitChild? row11395Orientation.signs box11395_2_gram23_run0 0 0 3 6 (166224890194741) false = box11395_2_gram23_left := by decide +kernel

private def box11395_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_2_gram23_run0 0 0 3 6 (166224890194741) true).map Grid.toRows)
private def box11395_2_gram23_right : Option (Grid 12) := box11395_2_gram23_rightRows.map Grid.ofRows
private theorem box11395_2_gram23_right_eq : splitChild? row11395Orientation.signs box11395_2_gram23_run0 0 0 3 6 (166224890194741) true = box11395_2_gram23_right := by decide +kernel

private def box11395_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram23_left.bind (run row11395Orientation.signs 32 0x30b7b38770b6b086b0846084b864b364865376538043b37265324031b36032406430431064b840b88475b0846084745342534031b4807480431064b840b8b086b084865365324031b480431040b832b6b486b08660847063b372648064b8b276768586537653645265324031b480b0636582b372b36243818170b2768673706376537632))).map Grid.toRows)
private def box11395_2_gram24_run0 : Option (Grid 12) := box11395_2_gram24_run0Rows.map Grid.ofRows
private theorem box11395_2_gram24_run0_eq : (box11395_2_gram23_left.bind (run row11395Orientation.signs 32 0x30b7b38770b6b086b0846084b864b364865376538043b37265324031b36032406430431064b840b88475b0846084745342534031b4807480431064b840b8b086b084865365324031b480431040b832b6b486b08660847063b372648064b8b276768586537653645265324031b480b0636582b372b36243818170b2768673706376537632)) = box11395_2_gram24_run0 := by decide +kernel

private def box11395_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram24_run0.bind (run row11395Orientation.signs 32 0x30b7b38770b6b086b0846084b864b364865376538043b37265324031b36032406430431064b840b88475b0846084745342534031b4807480431064b840b8b086b0848653))).map Grid.toRows)
private def box11395_2_gram24_run32 : Option (Grid 12) := box11395_2_gram24_run32Rows.map Grid.ofRows
private theorem box11395_2_gram24_run32_eq : (box11395_2_gram24_run0.bind (run row11395Orientation.signs 32 0x30b7b38770b6b086b0846084b864b364865376538043b37265324031b36032406430431064b840b88475b0846084745342534031b4807480431064b840b8b086b0848653)) = box11395_2_gram24_run32 := by decide +kernel

private def box11395_2_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram24_run32.bind (run row11395Orientation.signs 2 0x30b7b387))).map Grid.toRows)
private def box11395_2_gram24_run64 : Option (Grid 12) := box11395_2_gram24_run64Rows.map Grid.ofRows
private theorem box11395_2_gram24_run64_eq : (box11395_2_gram24_run32.bind (run row11395Orientation.signs 2 0x30b7b387)) = box11395_2_gram24_run64 := by decide +kernel

private theorem box11395_2_gram24_run : box11395_2_gram23_left.bind (run row11395Orientation.signs 66 0x30b7b38770b6b086b0846084b864b364865376538043b37265324031b36032406430431064b840b88475b0846084745342534031b4807480431064b840b8b086b084865365324031b480431040b832b6b486b08660847063b372648064b8b276768586537653645265324031b480b0636582b372b36243818170b2768673706376537632) = box11395_2_gram24_run64 :=
  run_from_eq row11395Orientation.signs 32 34 0x30b7b38770b6b086b0846084b864b364865376538043b37265324031b36032406430431064b840b88475b0846084745342534031b4807480431064b840b8b086b084865365324031b480431040b832b6b486b08660847063b372648064b8b276768586537653645265324031b480b0636582b372b36243818170b2768673706376537632 box11395_2_gram24_run0_eq (run_from_eq row11395Orientation.signs 32 2 0x30b7b38770b6b086b0846084b864b364865376538043b37265324031b36032406430431064b840b88475b0846084745342534031b4807480431064b840b8b086b0848653 box11395_2_gram24_run32_eq (box11395_2_gram24_run64_eq))

def box11395_2_gram24 : Tree 12 := .close 66 0x30b7b38770b6b086b0846084b864b364865376538043b37265324031b36032406430431064b840b88475b0846084745342534031b4807480431064b840b8b086b084865365324031b480431040b832b6b486b08660847063b372648064b8b276768586537653645265324031b480b0636582b372b36243818170b2768673706376537632
private theorem box11395_2_gram24_checked : box11395_2_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box11395_2_gram24_run (by decide +kernel)

private def box11395_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram23_right.bind (run row11395Orientation.signs 10 0x32b7b386b286b276728582656583867365828630))).map Grid.toRows)
private def box11395_2_gram25_run0 : Option (Grid 12) := box11395_2_gram25_run0Rows.map Grid.ofRows
private theorem box11395_2_gram25_run0_eq : (box11395_2_gram23_right.bind (run row11395Orientation.signs 10 0x32b7b386b286b276728582656583867365828630)) = box11395_2_gram25_run0 := by decide +kernel

private theorem box11395_2_gram25_run : box11395_2_gram23_right.bind (run row11395Orientation.signs 10 0x32b7b386b286b276728582656583867365828630) = box11395_2_gram25_run0 :=
  box11395_2_gram25_run0_eq

def box11395_2_gram25 : Tree 12 := .close 10 0x32b7b386b286b276728582656583867365828630
private theorem box11395_2_gram25_checked : box11395_2_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box11395_2_gram25_run (by decide +kernel)

def box11395_2_gram23 : Tree 12 := .split 4 0x7285825382736032 3 6 (166224890194741) box11395_2_gram24 box11395_2_gram25
private theorem box11395_2_gram23_checked : box11395_2_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box11395_2_gram23_run box11395_2_gram23_left_eq box11395_2_gram23_right_eq box11395_2_gram24_checked box11395_2_gram25_checked

private def box11395_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_2_gram22_right.bind (run row11395Orientation.signs 4 0x3041432140212130))).map Grid.toRows)
private def box11395_2_gram26_run0 : Option (Grid 12) := box11395_2_gram26_run0Rows.map Grid.ofRows
private theorem box11395_2_gram26_run0_eq : (box11395_2_gram22_right.bind (run row11395Orientation.signs 4 0x3041432140212130)) = box11395_2_gram26_run0 := by decide +kernel

private theorem box11395_2_gram26_run : box11395_2_gram22_right.bind (run row11395Orientation.signs 4 0x3041432140212130) = box11395_2_gram26_run0 :=
  box11395_2_gram26_run0_eq

def box11395_2_gram26 : Tree 12 := .close 4 0x3041432140212130
private theorem box11395_2_gram26_checked : box11395_2_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box11395_2_gram26_run (by decide +kernel)

def box11395_2_gram22 : Tree 12 := .split 1 0x6453 2 3 (78171966454657) box11395_2_gram23 box11395_2_gram26
private theorem box11395_2_gram22_checked : box11395_2_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box11395_2_gram22_run box11395_2_gram22_left_eq box11395_2_gram22_right_eq box11395_2_gram23_checked box11395_2_gram26_checked

def box11395_2_gram12 : Tree 12 := .split 0 0x0 3 6 (127553589530170) box11395_2_gram13 box11395_2_gram22
private theorem box11395_2_gram12_checked : box11395_2_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_2_gram12_run box11395_2_gram12_left_eq box11395_2_gram12_right_eq box11395_2_gram13_checked box11395_2_gram22_checked

def box11395_2_gram0 : Tree 12 := .split 7 0x403132704381a184425381436372 3 6 (50210988201028) box11395_2_gram1 box11395_2_gram12
private theorem box11395_2_gram0_checked : box11395_2_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_2_start = true :=
  Tree.checkToFrom_split_eq box11395_2_gram0_run box11395_2_gram0_left_eq box11395_2_gram0_right_eq box11395_2_gram1_checked box11395_2_gram12_checked

def box11395_2 : CoherenceTree 12 := .box box11395_2_gram0

theorem box11395_2_checked : box11395_2.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11395_2_gram0)
    box11395_2_start_eq box11395_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
