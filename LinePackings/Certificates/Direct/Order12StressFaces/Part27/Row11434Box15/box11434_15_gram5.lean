module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15.Bounds

/-! # Gram checks for row 11434 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11434_15_gram5_run : box11434_15_gram4_left.bind (run row11434Orientation.signs 0 0x0) = box11434_15_gram4_left :=
  run_from_zero row11434Orientation.signs 0 box11434_15_gram4_left

private def box11434_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram4_left 0 0 5 6 (91078737204371) false).map Grid.toRows)
private def box11434_15_gram5_left : Option (Grid 12) := box11434_15_gram5_leftRows.map Grid.ofRows
private theorem box11434_15_gram5_left_eq : splitChild? row11434Orientation.signs box11434_15_gram4_left 0 0 5 6 (91078737204371) false = box11434_15_gram5_left := by decide +kernel

private def box11434_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram4_left 0 0 5 6 (91078737204371) true).map Grid.toRows)
private def box11434_15_gram5_right : Option (Grid 12) := box11434_15_gram5_rightRows.map Grid.ofRows
private theorem box11434_15_gram5_right_eq : splitChild? row11434Orientation.signs box11434_15_gram4_left 0 0 5 6 (91078737204371) true = box11434_15_gram5_right := by decide +kernel

private def box11434_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram5_left.bind (run row11434Orientation.signs 1 0xa265))).map Grid.toRows)
private def box11434_15_gram6_run0 : Option (Grid 12) := box11434_15_gram6_run0Rows.map Grid.ofRows
private theorem box11434_15_gram6_run0_eq : (box11434_15_gram5_left.bind (run row11434Orientation.signs 1 0xa265)) = box11434_15_gram6_run0 := by decide +kernel

private theorem box11434_15_gram6_run : box11434_15_gram5_left.bind (run row11434Orientation.signs 1 0xa265) = box11434_15_gram6_run0 :=
  box11434_15_gram6_run0_eq

private def box11434_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram6_run0 0 0 5 9 (47221522234345) false).map Grid.toRows)
private def box11434_15_gram6_left : Option (Grid 12) := box11434_15_gram6_leftRows.map Grid.ofRows
private theorem box11434_15_gram6_left_eq : splitChild? row11434Orientation.signs box11434_15_gram6_run0 0 0 5 9 (47221522234345) false = box11434_15_gram6_left := by decide +kernel

private def box11434_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram6_run0 0 0 5 9 (47221522234345) true).map Grid.toRows)
private def box11434_15_gram6_right : Option (Grid 12) := box11434_15_gram6_rightRows.map Grid.ofRows
private theorem box11434_15_gram6_right_eq : splitChild? row11434Orientation.signs box11434_15_gram6_run0 0 0 5 9 (47221522234345) true = box11434_15_gram6_right := by decide +kernel

private def box11434_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram6_left.bind (run row11434Orientation.signs 17 0x21303270703232707032327070327295403197b5b295437192a6b5967495a965a952))).map Grid.toRows)
private def box11434_15_gram7_run0 : Option (Grid 12) := box11434_15_gram7_run0Rows.map Grid.ofRows
private theorem box11434_15_gram7_run0_eq : (box11434_15_gram6_left.bind (run row11434Orientation.signs 17 0x21303270703232707032327070327295403197b5b295437192a6b5967495a965a952)) = box11434_15_gram7_run0 := by decide +kernel

private theorem box11434_15_gram7_run : box11434_15_gram6_left.bind (run row11434Orientation.signs 17 0x21303270703232707032327070327295403197b5b295437192a6b5967495a965a952) = box11434_15_gram7_run0 :=
  box11434_15_gram7_run0_eq

private def box11434_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram7_run0 0 0 5 6 (80878342995909) false).map Grid.toRows)
private def box11434_15_gram7_left : Option (Grid 12) := box11434_15_gram7_leftRows.map Grid.ofRows
private theorem box11434_15_gram7_left_eq : splitChild? row11434Orientation.signs box11434_15_gram7_run0 0 0 5 6 (80878342995909) false = box11434_15_gram7_left := by decide +kernel

private def box11434_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram7_run0 0 0 5 6 (80878342995909) true).map Grid.toRows)
private def box11434_15_gram7_right : Option (Grid 12) := box11434_15_gram7_rightRows.map Grid.ofRows
private theorem box11434_15_gram7_right_eq : splitChild? row11434Orientation.signs box11434_15_gram7_run0 0 0 5 6 (80878342995909) true = box11434_15_gram7_right := by decide +kernel

private def box11434_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram7_left.bind (run row11434Orientation.signs 32 0x219882a5918585a2859251929182514291328132823185a021309120321082ba21baa1b890a8b1949083a1b2b892938291728172a062a152605251428732324121304320321082ba21b87295b194b89287925082937291728172504287324031432082ba97b5b495b295729542658792859282ba92a642a6ba96b5966495a965a265))).map Grid.toRows)
private def box11434_15_gram8_run0 : Option (Grid 12) := box11434_15_gram8_run0Rows.map Grid.ofRows
private theorem box11434_15_gram8_run0_eq : (box11434_15_gram7_left.bind (run row11434Orientation.signs 32 0x219882a5918585a2859251929182514291328132823185a021309120321082ba21baa1b890a8b1949083a1b2b892938291728172a062a152605251428732324121304320321082ba21b87295b194b89287925082937291728172504287324031432082ba97b5b495b295729542658792859282ba92a642a6ba96b5966495a965a265)) = box11434_15_gram8_run0 := by decide +kernel

private def box11434_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram8_run0.bind (run row11434Orientation.signs 32 0x219882a5918585a2859251929182514291328132823185a021309120321082ba21baa1b890a8b1949083a1b2b892938291728172a062a15260525142873232412130))).map Grid.toRows)
private def box11434_15_gram8_run32 : Option (Grid 12) := box11434_15_gram8_run32Rows.map Grid.ofRows
private theorem box11434_15_gram8_run32_eq : (box11434_15_gram8_run0.bind (run row11434Orientation.signs 32 0x219882a5918585a2859251929182514291328132823185a021309120321082ba21baa1b890a8b1949083a1b2b892938291728172a062a15260525142873232412130)) = box11434_15_gram8_run32 := by decide +kernel

private def box11434_15_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram8_run32.bind (run row11434Orientation.signs 1 0x2198))).map Grid.toRows)
private def box11434_15_gram8_run64 : Option (Grid 12) := box11434_15_gram8_run64Rows.map Grid.ofRows
private theorem box11434_15_gram8_run64_eq : (box11434_15_gram8_run32.bind (run row11434Orientation.signs 1 0x2198)) = box11434_15_gram8_run64 := by decide +kernel

private theorem box11434_15_gram8_run : box11434_15_gram7_left.bind (run row11434Orientation.signs 65 0x219882a5918585a2859251929182514291328132823185a021309120321082ba21baa1b890a8b1949083a1b2b892938291728172a062a152605251428732324121304320321082ba21b87295b194b89287925082937291728172504287324031432082ba97b5b495b295729542658792859282ba92a642a6ba96b5966495a965a265) = box11434_15_gram8_run64 :=
  run_from_eq row11434Orientation.signs 32 33 0x219882a5918585a2859251929182514291328132823185a021309120321082ba21baa1b890a8b1949083a1b2b892938291728172a062a152605251428732324121304320321082ba21b87295b194b89287925082937291728172504287324031432082ba97b5b495b295729542658792859282ba92a642a6ba96b5966495a965a265 box11434_15_gram8_run0_eq (run_from_eq row11434Orientation.signs 32 1 0x219882a5918585a2859251929182514291328132823185a021309120321082ba21baa1b890a8b1949083a1b2b892938291728172a062a15260525142873232412130 box11434_15_gram8_run32_eq (box11434_15_gram8_run64_eq))

def box11434_15_gram8 : Tree 12 := .close 65 0x219882a5918585a2859251929182514291328132823185a021309120321082ba21baa1b890a8b1949083a1b2b892938291728172a062a152605251428732324121304320321082ba21b87295b194b89287925082937291728172504287324031432082ba97b5b495b295729542658792859282ba92a642a6ba96b5966495a965a265
private theorem box11434_15_gram8_checked : box11434_15_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box11434_15_gram8_run (by decide +kernel)

private def box11434_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram7_right.bind (run row11434Orientation.signs 32 0xa094a982823121303210218381328231213032102183817232412130432032414031213087923241432082bab2957295426592a642a6ba96b596a965a465a265))).map Grid.toRows)
private def box11434_15_gram9_run0 : Option (Grid 12) := box11434_15_gram9_run0Rows.map Grid.ofRows
private theorem box11434_15_gram9_run0_eq : (box11434_15_gram7_right.bind (run row11434Orientation.signs 32 0xa094a982823121303210218381328231213032102183817232412130432032414031213087923241432082bab2957295426592a642a6ba96b596a965a465a265)) = box11434_15_gram9_run0 := by decide +kernel

private theorem box11434_15_gram9_run : box11434_15_gram7_right.bind (run row11434Orientation.signs 32 0xa094a982823121303210218381328231213032102183817232412130432032414031213087923241432082bab2957295426592a642a6ba96b596a965a465a265) = box11434_15_gram9_run0 :=
  box11434_15_gram9_run0_eq

def box11434_15_gram9 : Tree 12 := .close 32 0xa094a982823121303210218381328231213032102183817232412130432032414031213087923241432082bab2957295426592a642a6ba96b596a965a465a265
private theorem box11434_15_gram9_checked : box11434_15_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box11434_15_gram9_run (by decide +kernel)

def box11434_15_gram7 : Tree 12 := .split 17 0x21303270703232707032327070327295403197b5b295437192a6b5967495a965a952 5 6 (80878342995909) box11434_15_gram8 box11434_15_gram9
private theorem box11434_15_gram7_checked : box11434_15_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box11434_15_gram7_run box11434_15_gram7_left_eq box11434_15_gram7_right_eq box11434_15_gram8_checked box11434_15_gram9_checked

private def box11434_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram6_right.bind (run row11434Orientation.signs 8 0x859282bab2764031a952437174956495))).map Grid.toRows)
private def box11434_15_gram10_run0 : Option (Grid 12) := box11434_15_gram10_run0Rows.map Grid.ofRows
private theorem box11434_15_gram10_run0_eq : (box11434_15_gram6_right.bind (run row11434Orientation.signs 8 0x859282bab2764031a952437174956495)) = box11434_15_gram10_run0 := by decide +kernel

private theorem box11434_15_gram10_run : box11434_15_gram6_right.bind (run row11434Orientation.signs 8 0x859282bab2764031a952437174956495) = box11434_15_gram10_run0 :=
  box11434_15_gram10_run0_eq

private def box11434_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram10_run0 0 0 5 6 (80878342995909) false).map Grid.toRows)
private def box11434_15_gram10_left : Option (Grid 12) := box11434_15_gram10_leftRows.map Grid.ofRows
private theorem box11434_15_gram10_left_eq : splitChild? row11434Orientation.signs box11434_15_gram10_run0 0 0 5 6 (80878342995909) false = box11434_15_gram10_left := by decide +kernel

private def box11434_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram10_run0 0 0 5 6 (80878342995909) true).map Grid.toRows)
private def box11434_15_gram10_right : Option (Grid 12) := box11434_15_gram10_rightRows.map Grid.ofRows
private theorem box11434_15_gram10_right_eq : splitChild? row11434Orientation.signs box11434_15_gram10_run0 0 0 5 6 (80878342995909) true = box11434_15_gram10_right := by decide +kernel

private def box11434_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram10_left.bind (run row11434Orientation.signs 32 0xa295a98282312130321021838132324121304320321021838172324140312130432072958792324140312130432082ba97b5b2954295426532414031432092a642a6ba96b5966495a965a465a265))).map Grid.toRows)
private def box11434_15_gram11_run0 : Option (Grid 12) := box11434_15_gram11_run0Rows.map Grid.ofRows
private theorem box11434_15_gram11_run0_eq : (box11434_15_gram10_left.bind (run row11434Orientation.signs 32 0xa295a98282312130321021838132324121304320321021838172324140312130432072958792324140312130432082ba97b5b2954295426532414031432092a642a6ba96b5966495a965a465a265)) = box11434_15_gram11_run0 := by decide +kernel

private def box11434_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram11_run0.bind (run row11434Orientation.signs 7 0xa295a98282312130321021838132))).map Grid.toRows)
private def box11434_15_gram11_run32 : Option (Grid 12) := box11434_15_gram11_run32Rows.map Grid.ofRows
private theorem box11434_15_gram11_run32_eq : (box11434_15_gram11_run0.bind (run row11434Orientation.signs 7 0xa295a98282312130321021838132)) = box11434_15_gram11_run32 := by decide +kernel

private theorem box11434_15_gram11_run : box11434_15_gram10_left.bind (run row11434Orientation.signs 39 0xa295a98282312130321021838132324121304320321021838172324140312130432072958792324140312130432082ba97b5b2954295426532414031432092a642a6ba96b5966495a965a465a265) = box11434_15_gram11_run32 :=
  run_from_eq row11434Orientation.signs 32 7 0xa295a98282312130321021838132324121304320321021838172324140312130432072958792324140312130432082ba97b5b2954295426532414031432092a642a6ba96b5966495a965a465a265 box11434_15_gram11_run0_eq (box11434_15_gram11_run32_eq)

def box11434_15_gram11 : Tree 12 := .close 39 0xa295a98282312130321021838132324121304320321021838172324140312130432072958792324140312130432082ba97b5b2954295426532414031432092a642a6ba96b5966495a965a465a265
private theorem box11434_15_gram11_checked : box11434_15_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box11434_15_gram11_run (by decide +kernel)

private def box11434_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram10_right.bind (run row11434Orientation.signs 32 0x82312130321082a686a5218386a285a28592865282312130321021838132324182312130432032102183817287323241403121304320879232414031213043207295324140312130432082ba97b5b295429532414031432085ba92a642a6ba96b5966495a965a465a265))).map Grid.toRows)
private def box11434_15_gram12_run0 : Option (Grid 12) := box11434_15_gram12_run0Rows.map Grid.ofRows
private theorem box11434_15_gram12_run0_eq : (box11434_15_gram10_right.bind (run row11434Orientation.signs 32 0x82312130321082a686a5218386a285a28592865282312130321021838132324182312130432032102183817287323241403121304320879232414031213043207295324140312130432082ba97b5b295429532414031432085ba92a642a6ba96b5966495a965a465a265)) = box11434_15_gram12_run0 := by decide +kernel

private def box11434_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram12_run0.bind (run row11434Orientation.signs 21 0x82312130321082a686a5218386a285a28592865282312130321021838132324182312130432032102183))).map Grid.toRows)
private def box11434_15_gram12_run32 : Option (Grid 12) := box11434_15_gram12_run32Rows.map Grid.ofRows
private theorem box11434_15_gram12_run32_eq : (box11434_15_gram12_run0.bind (run row11434Orientation.signs 21 0x82312130321082a686a5218386a285a28592865282312130321021838132324182312130432032102183)) = box11434_15_gram12_run32 := by decide +kernel

private theorem box11434_15_gram12_run : box11434_15_gram10_right.bind (run row11434Orientation.signs 53 0x82312130321082a686a5218386a285a28592865282312130321021838132324182312130432032102183817287323241403121304320879232414031213043207295324140312130432082ba97b5b295429532414031432085ba92a642a6ba96b5966495a965a465a265) = box11434_15_gram12_run32 :=
  run_from_eq row11434Orientation.signs 32 21 0x82312130321082a686a5218386a285a28592865282312130321021838132324182312130432032102183817287323241403121304320879232414031213043207295324140312130432082ba97b5b295429532414031432085ba92a642a6ba96b5966495a965a465a265 box11434_15_gram12_run0_eq (box11434_15_gram12_run32_eq)

def box11434_15_gram12 : Tree 12 := .close 53 0x82312130321082a686a5218386a285a28592865282312130321021838132324182312130432032102183817287323241403121304320879232414031213043207295324140312130432082ba97b5b295429532414031432085ba92a642a6ba96b5966495a965a465a265
private theorem box11434_15_gram12_checked : box11434_15_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box11434_15_gram12_run (by decide +kernel)

def box11434_15_gram10 : Tree 12 := .split 8 0x859282bab2764031a952437174956495 5 6 (80878342995909) box11434_15_gram11 box11434_15_gram12
private theorem box11434_15_gram10_checked : box11434_15_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box11434_15_gram10_run box11434_15_gram10_left_eq box11434_15_gram10_right_eq box11434_15_gram11_checked box11434_15_gram12_checked

def box11434_15_gram6 : Tree 12 := .split 1 0xa265 5 9 (47221522234345) box11434_15_gram7 box11434_15_gram10
private theorem box11434_15_gram6_checked : box11434_15_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box11434_15_gram6_run box11434_15_gram6_left_eq box11434_15_gram6_right_eq box11434_15_gram7_checked box11434_15_gram10_checked

private def box11434_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram5_right.bind (run row11434Orientation.signs 4 0x437185a686957465))).map Grid.toRows)
private def box11434_15_gram13_run0 : Option (Grid 12) := box11434_15_gram13_run0Rows.map Grid.ofRows
private theorem box11434_15_gram13_run0_eq : (box11434_15_gram5_right.bind (run row11434Orientation.signs 4 0x437185a686957465)) = box11434_15_gram13_run0 := by decide +kernel

private theorem box11434_15_gram13_run : box11434_15_gram5_right.bind (run row11434Orientation.signs 4 0x437185a686957465) = box11434_15_gram13_run0 :=
  box11434_15_gram13_run0_eq

private def box11434_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram13_run0 0 0 5 9 (47221522234345) false).map Grid.toRows)
private def box11434_15_gram13_left : Option (Grid 12) := box11434_15_gram13_leftRows.map Grid.ofRows
private theorem box11434_15_gram13_left_eq : splitChild? row11434Orientation.signs box11434_15_gram13_run0 0 0 5 9 (47221522234345) false = box11434_15_gram13_left := by decide +kernel

private def box11434_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram13_run0 0 0 5 9 (47221522234345) true).map Grid.toRows)
private def box11434_15_gram13_right : Option (Grid 12) := box11434_15_gram13_rightRows.map Grid.ofRows
private theorem box11434_15_gram13_right_eq : splitChild? row11434Orientation.signs box11434_15_gram13_run0 0 0 5 9 (47221522234345) true = box11434_15_gram13_right := by decide +kernel

private def box11434_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram13_left.bind (run row11434Orientation.signs 1 0x5194))).map Grid.toRows)
private def box11434_15_gram14_run0 : Option (Grid 12) := box11434_15_gram14_run0Rows.map Grid.ofRows
private theorem box11434_15_gram14_run0_eq : (box11434_15_gram13_left.bind (run row11434Orientation.signs 1 0x5194)) = box11434_15_gram14_run0 := by decide +kernel

private theorem box11434_15_gram14_run : box11434_15_gram13_left.bind (run row11434Orientation.signs 1 0x5194) = box11434_15_gram14_run0 :=
  box11434_15_gram14_run0_eq

private def box11434_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram14_run0 0 0 5 6 (101279131412832) false).map Grid.toRows)
private def box11434_15_gram14_left : Option (Grid 12) := box11434_15_gram14_leftRows.map Grid.ofRows
private theorem box11434_15_gram14_left_eq : splitChild? row11434Orientation.signs box11434_15_gram14_run0 0 0 5 6 (101279131412832) false = box11434_15_gram14_left := by decide +kernel

private def box11434_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram14_run0 0 0 5 6 (101279131412832) true).map Grid.toRows)
private def box11434_15_gram14_right : Option (Grid 12) := box11434_15_gram14_rightRows.map Grid.ofRows
private theorem box11434_15_gram14_right_eq : splitChild? row11434Orientation.signs box11434_15_gram14_run0 0 0 5 6 (101279131412832) true = box11434_15_gram14_right := by decide +kernel

private def box11434_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram14_left.bind (run row11434Orientation.signs 23 0x82312130321021833210218381723241213072958792324182ba97b5b295426592a642a6ba96b596a965a465a265))).map Grid.toRows)
private def box11434_15_gram15_run0 : Option (Grid 12) := box11434_15_gram15_run0Rows.map Grid.ofRows
private theorem box11434_15_gram15_run0_eq : (box11434_15_gram14_left.bind (run row11434Orientation.signs 23 0x82312130321021833210218381723241213072958792324182ba97b5b295426592a642a6ba96b596a965a465a265)) = box11434_15_gram15_run0 := by decide +kernel

private theorem box11434_15_gram15_run : box11434_15_gram14_left.bind (run row11434Orientation.signs 23 0x82312130321021833210218381723241213072958792324182ba97b5b295426592a642a6ba96b596a965a465a265) = box11434_15_gram15_run0 :=
  box11434_15_gram15_run0_eq

def box11434_15_gram15 : Tree 12 := .close 23 0x82312130321021833210218381723241213072958792324182ba97b5b295426592a642a6ba96b596a965a465a265
private theorem box11434_15_gram15_checked : box11434_15_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box11434_15_gram15_run (by decide +kernel)

private def box11434_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram14_right.bind (run row11434Orientation.signs 32 0x9231932121309120321090a821955194218391728172a062213091205120321090a892a6609590856085905487925082a062a9529052215082ba97b58695b29560855082937285ba82ba86a992a6ba96b596b2768695a9659765a26576545062))).map Grid.toRows)
private def box11434_15_gram16_run0 : Option (Grid 12) := box11434_15_gram16_run0Rows.map Grid.ofRows
private theorem box11434_15_gram16_run0_eq : (box11434_15_gram14_right.bind (run row11434Orientation.signs 32 0x9231932121309120321090a821955194218391728172a062213091205120321090a892a6609590856085905487925082a062a9529052215082ba97b58695b29560855082937285ba82ba86a992a6ba96b596b2768695a9659765a26576545062)) = box11434_15_gram16_run0 := by decide +kernel

private def box11434_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram16_run0.bind (run row11434Orientation.signs 16 0x9231932121309120321090a821955194218391728172a0622130912051203210))).map Grid.toRows)
private def box11434_15_gram16_run32 : Option (Grid 12) := box11434_15_gram16_run32Rows.map Grid.ofRows
private theorem box11434_15_gram16_run32_eq : (box11434_15_gram16_run0.bind (run row11434Orientation.signs 16 0x9231932121309120321090a821955194218391728172a0622130912051203210)) = box11434_15_gram16_run32 := by decide +kernel

private theorem box11434_15_gram16_run : box11434_15_gram14_right.bind (run row11434Orientation.signs 48 0x9231932121309120321090a821955194218391728172a062213091205120321090a892a6609590856085905487925082a062a9529052215082ba97b58695b29560855082937285ba82ba86a992a6ba96b596b2768695a9659765a26576545062) = box11434_15_gram16_run32 :=
  run_from_eq row11434Orientation.signs 32 16 0x9231932121309120321090a821955194218391728172a062213091205120321090a892a6609590856085905487925082a062a9529052215082ba97b58695b29560855082937285ba82ba86a992a6ba96b596b2768695a9659765a26576545062 box11434_15_gram16_run0_eq (box11434_15_gram16_run32_eq)

def box11434_15_gram16 : Tree 12 := .close 48 0x9231932121309120321090a821955194218391728172a062213091205120321090a892a6609590856085905487925082a062a9529052215082ba97b58695b29560855082937285ba82ba86a992a6ba96b596b2768695a9659765a26576545062
private theorem box11434_15_gram16_checked : box11434_15_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box11434_15_gram16_run (by decide +kernel)

def box11434_15_gram14 : Tree 12 := .split 1 0x5194 5 6 (101279131412832) box11434_15_gram15 box11434_15_gram16
private theorem box11434_15_gram14_checked : box11434_15_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box11434_15_gram14_run box11434_15_gram14_left_eq box11434_15_gram14_right_eq box11434_15_gram15_checked box11434_15_gram16_checked

private theorem box11434_15_gram17_run : box11434_15_gram13_right.bind (run row11434Orientation.signs 0 0x0) = box11434_15_gram13_right :=
  run_from_zero row11434Orientation.signs 0 box11434_15_gram13_right

private def box11434_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram13_right 0 0 5 6 (101279131412832) false).map Grid.toRows)
private def box11434_15_gram17_left : Option (Grid 12) := box11434_15_gram17_leftRows.map Grid.ofRows
private theorem box11434_15_gram17_left_eq : splitChild? row11434Orientation.signs box11434_15_gram13_right 0 0 5 6 (101279131412832) false = box11434_15_gram17_left := by decide +kernel

private def box11434_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram13_right 0 0 5 6 (101279131412832) true).map Grid.toRows)
private def box11434_15_gram17_right : Option (Grid 12) := box11434_15_gram17_rightRows.map Grid.ofRows
private theorem box11434_15_gram17_right_eq : splitChild? row11434Orientation.signs box11434_15_gram13_right 0 0 5 6 (101279131412832) true = box11434_15_gram17_right := by decide +kernel

private def box11434_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram17_left.bind (run row11434Orientation.signs 32 0x318281328231213032102183817232412130432082bab27676958792324140312130432082bab27697b542953241403192a642a6ba96b5966495a965a465a265))).map Grid.toRows)
private def box11434_15_gram18_run0 : Option (Grid 12) := box11434_15_gram18_run0Rows.map Grid.ofRows
private theorem box11434_15_gram18_run0_eq : (box11434_15_gram17_left.bind (run row11434Orientation.signs 32 0x318281328231213032102183817232412130432082bab27676958792324140312130432082bab27697b542953241403192a642a6ba96b5966495a965a465a265)) = box11434_15_gram18_run0 := by decide +kernel

private theorem box11434_15_gram18_run : box11434_15_gram17_left.bind (run row11434Orientation.signs 32 0x318281328231213032102183817232412130432082bab27676958792324140312130432082bab27697b542953241403192a642a6ba96b5966495a965a465a265) = box11434_15_gram18_run0 :=
  box11434_15_gram18_run0_eq

def box11434_15_gram18 : Tree 12 := .close 32 0x318281328231213032102183817232412130432082bab27676958792324140312130432082bab27697b542953241403192a642a6ba96b5966495a965a465a265
private theorem box11434_15_gram18_checked : box11434_15_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box11434_15_gram18_run (by decide +kernel)

private def box11434_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram17_right.bind (run row11434Orientation.signs 22 0x82312130321082bab276218381722130321076b921878792978282bab2a692a6ba96b276a9659765a2657654))).map Grid.toRows)
private def box11434_15_gram19_run0 : Option (Grid 12) := box11434_15_gram19_run0Rows.map Grid.ofRows
private theorem box11434_15_gram19_run0_eq : (box11434_15_gram17_right.bind (run row11434Orientation.signs 22 0x82312130321082bab276218381722130321076b921878792978282bab2a692a6ba96b276a9659765a2657654)) = box11434_15_gram19_run0 := by decide +kernel

private theorem box11434_15_gram19_run : box11434_15_gram17_right.bind (run row11434Orientation.signs 22 0x82312130321082bab276218381722130321076b921878792978282bab2a692a6ba96b276a9659765a2657654) = box11434_15_gram19_run0 :=
  box11434_15_gram19_run0_eq

def box11434_15_gram19 : Tree 12 := .close 22 0x82312130321082bab276218381722130321076b921878792978282bab2a692a6ba96b276a9659765a2657654
private theorem box11434_15_gram19_checked : box11434_15_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box11434_15_gram19_run (by decide +kernel)

def box11434_15_gram17 : Tree 12 := .split 0 0x0 5 6 (101279131412832) box11434_15_gram18 box11434_15_gram19
private theorem box11434_15_gram17_checked : box11434_15_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box11434_15_gram17_run box11434_15_gram17_left_eq box11434_15_gram17_right_eq box11434_15_gram18_checked box11434_15_gram19_checked

def box11434_15_gram13 : Tree 12 := .split 4 0x437185a686957465 5 9 (47221522234345) box11434_15_gram14 box11434_15_gram17
private theorem box11434_15_gram13_checked : box11434_15_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box11434_15_gram13_run box11434_15_gram13_left_eq box11434_15_gram13_right_eq box11434_15_gram14_checked box11434_15_gram17_checked

def box11434_15_gram5 : Tree 12 := .split 0 0x0 5 6 (91078737204371) box11434_15_gram6 box11434_15_gram13
theorem box11434_15_gram5_checked : box11434_15_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_15_gram5_run box11434_15_gram5_left_eq box11434_15_gram5_right_eq box11434_15_gram6_checked box11434_15_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
