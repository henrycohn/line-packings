module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.Bounds

/-! # Gram checks for row 23860 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_18_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram6_right.bind (run row23860Orientation.signs 1 0x9530))).map Grid.toRows)
private def box23860_18_gram22_run0 : Option (Grid 12) := box23860_18_gram22_run0Rows.map Grid.ofRows
private theorem box23860_18_gram22_run0_eq : (box23860_18_gram6_right.bind (run row23860Orientation.signs 1 0x9530)) = box23860_18_gram22_run0 := by decide +kernel

private theorem box23860_18_gram22_run : box23860_18_gram6_right.bind (run row23860Orientation.signs 1 0x9530) = box23860_18_gram22_run0 :=
  box23860_18_gram22_run0_eq

private def box23860_18_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram22_run0 0 0 1 11 (80291163546456) false).map Grid.toRows)
private def box23860_18_gram22_left : Option (Grid 12) := box23860_18_gram22_leftRows.map Grid.ofRows
private theorem box23860_18_gram22_left_eq : splitChild? row23860Orientation.signs box23860_18_gram22_run0 0 0 1 11 (80291163546456) false = box23860_18_gram22_left := by decide +kernel

private def box23860_18_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram22_run0 0 0 1 11 (80291163546456) true).map Grid.toRows)
private def box23860_18_gram22_right : Option (Grid 12) := box23860_18_gram22_rightRows.map Grid.ofRows
private theorem box23860_18_gram22_right_eq : splitChild? row23860Orientation.signs box23860_18_gram22_run0 0 0 1 11 (80291163546456) true = box23860_18_gram22_right := by decide +kernel

private def box23860_18_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram22_left.bind (run row23860Orientation.signs 5 0x91b0b960a5b454b1b051))).map Grid.toRows)
private def box23860_18_gram23_run0 : Option (Grid 12) := box23860_18_gram23_run0Rows.map Grid.ofRows
private theorem box23860_18_gram23_run0_eq : (box23860_18_gram22_left.bind (run row23860Orientation.signs 5 0x91b0b960a5b454b1b051)) = box23860_18_gram23_run0 := by decide +kernel

private theorem box23860_18_gram23_run : box23860_18_gram22_left.bind (run row23860Orientation.signs 5 0x91b0b960a5b454b1b051) = box23860_18_gram23_run0 :=
  box23860_18_gram23_run0_eq

private def box23860_18_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram23_run0 0 0 0 5 (197042188847184) false).map Grid.toRows)
private def box23860_18_gram23_left : Option (Grid 12) := box23860_18_gram23_leftRows.map Grid.ofRows
private theorem box23860_18_gram23_left_eq : splitChild? row23860Orientation.signs box23860_18_gram23_run0 0 0 0 5 (197042188847184) false = box23860_18_gram23_left := by decide +kernel

private def box23860_18_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram23_run0 0 0 0 5 (197042188847184) true).map Grid.toRows)
private def box23860_18_gram23_right : Option (Grid 12) := box23860_18_gram23_rightRows.map Grid.ofRows
private theorem box23860_18_gram23_right_eq : splitChild? row23860Orientation.signs box23860_18_gram23_run0 0 0 0 5 (197042188847184) true = box23860_18_gram23_right := by decide +kernel

private def box23860_18_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram23_left.bind (run row23860Orientation.signs 32 0x9043604294b064b0b9609043604294b064b0b960a243a372604264b0a243a372604264b0a243a3724253a243a3726042753264b032407385425332404253324042534351b0514051953121505310))).map Grid.toRows)
private def box23860_18_gram24_run0 : Option (Grid 12) := box23860_18_gram24_run0Rows.map Grid.ofRows
private theorem box23860_18_gram24_run0_eq : (box23860_18_gram23_left.bind (run row23860Orientation.signs 32 0x9043604294b064b0b9609043604294b064b0b960a243a372604264b0a243a372604264b0a243a3724253a243a3726042753264b032407385425332404253324042534351b0514051953121505310)) = box23860_18_gram24_run0 := by decide +kernel

private def box23860_18_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram24_run0.bind (run row23860Orientation.signs 7 0x9043604294b064b0b96090436042))).map Grid.toRows)
private def box23860_18_gram24_run32 : Option (Grid 12) := box23860_18_gram24_run32Rows.map Grid.ofRows
private theorem box23860_18_gram24_run32_eq : (box23860_18_gram24_run0.bind (run row23860Orientation.signs 7 0x9043604294b064b0b96090436042)) = box23860_18_gram24_run32 := by decide +kernel

private theorem box23860_18_gram24_run : box23860_18_gram23_left.bind (run row23860Orientation.signs 39 0x9043604294b064b0b9609043604294b064b0b960a243a372604264b0a243a372604264b0a243a3724253a243a3726042753264b032407385425332404253324042534351b0514051953121505310) = box23860_18_gram24_run32 :=
  run_from_eq row23860Orientation.signs 32 7 0x9043604294b064b0b9609043604294b064b0b960a243a372604264b0a243a372604264b0a243a3724253a243a3726042753264b032407385425332404253324042534351b0514051953121505310 box23860_18_gram24_run0_eq (box23860_18_gram24_run32_eq)

private def box23860_18_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram24_run32 0 0 1 11 (74593787878002) false).map Grid.toRows)
private def box23860_18_gram24_left : Option (Grid 12) := box23860_18_gram24_leftRows.map Grid.ofRows
private theorem box23860_18_gram24_left_eq : splitChild? row23860Orientation.signs box23860_18_gram24_run32 0 0 1 11 (74593787878002) false = box23860_18_gram24_left := by decide +kernel

private def box23860_18_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram24_run32 0 0 1 11 (74593787878002) true).map Grid.toRows)
private def box23860_18_gram24_right : Option (Grid 12) := box23860_18_gram24_rightRows.map Grid.ofRows
private theorem box23860_18_gram24_right_eq : splitChild? row23860Orientation.signs box23860_18_gram24_run32 0 0 1 11 (74593787878002) true = box23860_18_gram24_right := by decide +kernel

private def box23860_18_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram24_left.bind (run row23860Orientation.signs 32 0x7186817676a471a4a164a693a1936193a643a3728642764263428432813286b1768164b091b061b0b96032407420712071b974a973b8b79894a782a7a895b795a39597a461939753825342532153a5439543a243904363426042713298b186b194b064b061b0b9603240742074a994a7a395738597a4619397534253a54395439043634260427532743294b064b0b96032407420a395738598b394534253a54395439043a3726042753270324351405194b064b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_18_gram25_run0 : Option (Grid 12) := box23860_18_gram25_run0Rows.map Grid.ofRows
private theorem box23860_18_gram25_run0_eq : (box23860_18_gram24_left.bind (run row23860Orientation.signs 32 0x7186817676a471a4a164a693a1936193a643a3728642764263428432813286b1768164b091b061b0b96032407420712071b974a973b8b79894a782a7a895b795a39597a461939753825342532153a5439543a243904363426042713298b186b194b064b061b0b9603240742074a994a7a395738597a4619397534253a54395439043634260427532743294b064b0b96032407420a395738598b394534253a54395439043a3726042753270324351405194b064b0b9603240b3107385425385b154b1b051)) = box23860_18_gram25_run0 := by decide +kernel

private def box23860_18_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram25_run0.bind (run row23860Orientation.signs 32 0x7186817676a471a4a164a693a1936193a643a3728642764263428432813286b1768164b091b061b0b96032407420712071b974a973b8b79894a782a7a895b795a39597a461939753825342532153a5439543a243904363426042713298b186b194b064b061b0b9603240742074a994a7a395738597a4619397534253a543954390436342))).map Grid.toRows)
private def box23860_18_gram25_run32 : Option (Grid 12) := box23860_18_gram25_run32Rows.map Grid.ofRows
private theorem box23860_18_gram25_run32_eq : (box23860_18_gram25_run0.bind (run row23860Orientation.signs 32 0x7186817676a471a4a164a693a1936193a643a3728642764263428432813286b1768164b091b061b0b96032407420712071b974a973b8b79894a782a7a895b795a39597a461939753825342532153a5439543a243904363426042713298b186b194b064b061b0b9603240742074a994a7a395738597a4619397534253a543954390436342)) = box23860_18_gram25_run32 := by decide +kernel

private def box23860_18_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram25_run32.bind (run row23860Orientation.signs 32 0x7186817676a471a4a164a693a1936193a643a3728642764263428432813286b1768164b091b061b0b96032407420712071b974a973b8b79894a782a7a895b795a39597a4))).map Grid.toRows)
private def box23860_18_gram25_run64 : Option (Grid 12) := box23860_18_gram25_run64Rows.map Grid.ofRows
private theorem box23860_18_gram25_run64_eq : (box23860_18_gram25_run32.bind (run row23860Orientation.signs 32 0x7186817676a471a4a164a693a1936193a643a3728642764263428432813286b1768164b091b061b0b96032407420712071b974a973b8b79894a782a7a895b795a39597a4)) = box23860_18_gram25_run64 := by decide +kernel

private def box23860_18_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram25_run64.bind (run row23860Orientation.signs 2 0x71868176))).map Grid.toRows)
private def box23860_18_gram25_run96 : Option (Grid 12) := box23860_18_gram25_run96Rows.map Grid.ofRows
private theorem box23860_18_gram25_run96_eq : (box23860_18_gram25_run64.bind (run row23860Orientation.signs 2 0x71868176)) = box23860_18_gram25_run96 := by decide +kernel

private theorem box23860_18_gram25_run : box23860_18_gram24_left.bind (run row23860Orientation.signs 98 0x7186817676a471a4a164a693a1936193a643a3728642764263428432813286b1768164b091b061b0b96032407420712071b974a973b8b79894a782a7a895b795a39597a461939753825342532153a5439543a243904363426042713298b186b194b064b061b0b9603240742074a994a7a395738597a4619397534253a54395439043634260427532743294b064b0b96032407420a395738598b394534253a54395439043a3726042753270324351405194b064b0b9603240b3107385425385b154b1b051) = box23860_18_gram25_run96 :=
  run_from_eq row23860Orientation.signs 32 66 0x7186817676a471a4a164a693a1936193a643a3728642764263428432813286b1768164b091b061b0b96032407420712071b974a973b8b79894a782a7a895b795a39597a461939753825342532153a5439543a243904363426042713298b186b194b064b061b0b9603240742074a994a7a395738597a4619397534253a54395439043634260427532743294b064b0b96032407420a395738598b394534253a54395439043a3726042753270324351405194b064b0b9603240b3107385425385b154b1b051 box23860_18_gram25_run0_eq (run_from_eq row23860Orientation.signs 32 34 0x7186817676a471a4a164a693a1936193a643a3728642764263428432813286b1768164b091b061b0b96032407420712071b974a973b8b79894a782a7a895b795a39597a461939753825342532153a5439543a243904363426042713298b186b194b064b061b0b9603240742074a994a7a395738597a4619397534253a543954390436342 box23860_18_gram25_run32_eq (run_from_eq row23860Orientation.signs 32 2 0x7186817676a471a4a164a693a1936193a643a3728642764263428432813286b1768164b091b061b0b96032407420712071b974a973b8b79894a782a7a895b795a39597a4 box23860_18_gram25_run64_eq (box23860_18_gram25_run96_eq)))

def box23860_18_gram25 : Tree 12 := .close 98 0x7186817676a471a4a164a693a1936193a643a3728642764263428432813286b1768164b091b061b0b96032407420712071b974a973b8b79894a782a7a895b795a39597a461939753825342532153a5439543a243904363426042713298b186b194b064b061b0b9603240742074a994a7a395738597a4619397534253a54395439043634260427532743294b064b0b96032407420a395738598b394534253a54395439043a3726042753270324351405194b064b0b9603240b3107385425385b154b1b051
private theorem box23860_18_gram25_checked : box23860_18_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram24_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram25_run (by decide +kernel)

private def box23860_18_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram24_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543ba90ba4043a9a3b8a895a395a87598b3a5439543a07294b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a39442539043604294b064b0b960604270324351405164b0b310425385b154b1b051))).map Grid.toRows)
private def box23860_18_gram26_run0 : Option (Grid 12) := box23860_18_gram26_run0Rows.map Grid.ofRows
private theorem box23860_18_gram26_run0_eq : (box23860_18_gram24_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543ba90ba4043a9a3b8a895a395a87598b3a5439543a07294b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a39442539043604294b064b0b960604270324351405164b0b310425385b154b1b051)) = box23860_18_gram26_run0 := by decide +kernel

private def box23860_18_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram26_run0.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543ba90ba4043a9a3b8a895a395a87598b3a5439543a07294b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043))).map Grid.toRows)
private def box23860_18_gram26_run32 : Option (Grid 12) := box23860_18_gram26_run32Rows.map Grid.ofRows
private theorem box23860_18_gram26_run32_eq : (box23860_18_gram26_run0.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543ba90ba4043a9a3b8a895a395a87598b3a5439543a07294b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043)) = box23860_18_gram26_run32 := by decide +kernel

private def box23860_18_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram26_run32.bind (run row23860Orientation.signs 5 0x43a9a3b8a895a875a543))).map Grid.toRows)
private def box23860_18_gram26_run64 : Option (Grid 12) := box23860_18_gram26_run64Rows.map Grid.ofRows
private theorem box23860_18_gram26_run64_eq : (box23860_18_gram26_run32.bind (run row23860Orientation.signs 5 0x43a9a3b8a895a875a543)) = box23860_18_gram26_run64 := by decide +kernel

private theorem box23860_18_gram26_run : box23860_18_gram24_right.bind (run row23860Orientation.signs 69 0x43a9a3b8a895a875a543ba90ba4043a9a3b8a895a395a87598b3a5439543a07294b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a39442539043604294b064b0b960604270324351405164b0b310425385b154b1b051) = box23860_18_gram26_run64 :=
  run_from_eq row23860Orientation.signs 32 37 0x43a9a3b8a895a875a543ba90ba4043a9a3b8a895a395a87598b3a5439543a07294b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a39442539043604294b064b0b960604270324351405164b0b310425385b154b1b051 box23860_18_gram26_run0_eq (run_from_eq row23860Orientation.signs 32 5 0x43a9a3b8a895a875a543ba90ba4043a9a3b8a895a395a87598b3a5439543a07294b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043 box23860_18_gram26_run32_eq (box23860_18_gram26_run64_eq))

def box23860_18_gram26 : Tree 12 := .close 69 0x43a9a3b8a895a875a543ba90ba4043a9a3b8a895a395a87598b3a5439543a07294b0ba90b960ba40a395a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043604294b064b0b9603240a39442539043604294b064b0b960604270324351405164b0b310425385b154b1b051
private theorem box23860_18_gram26_checked : box23860_18_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram24_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram26_run (by decide +kernel)

def box23860_18_gram24 : Tree 12 := .split 39 0x9043604294b064b0b9609043604294b064b0b960a243a372604264b0a243a372604264b0a243a3724253a243a3726042753264b032407385425332404253324042534351b0514051953121505310 1 11 (74593787878002) box23860_18_gram25 box23860_18_gram26
private theorem box23860_18_gram24_checked : box23860_18_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram23_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram24_run box23860_18_gram24_left_eq box23860_18_gram24_right_eq box23860_18_gram25_checked box23860_18_gram26_checked

private def box23860_18_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram23_right.bind (run row23860Orientation.signs 32 0xa395a543a2439043a395a5439543604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a543954390436042703294b064b0b960a3954253a54395439043604294b064b0b9603240a3949043604294b064b04253904394b0b9603240945342534351b051405195315310))).map Grid.toRows)
private def box23860_18_gram27_run0 : Option (Grid 12) := box23860_18_gram27_run0Rows.map Grid.ofRows
private theorem box23860_18_gram27_run0_eq : (box23860_18_gram23_right.bind (run row23860Orientation.signs 32 0xa395a543a2439043a395a5439543604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a543954390436042703294b064b0b960a3954253a54395439043604294b064b0b9603240a3949043604294b064b04253904394b0b9603240945342534351b051405195315310)) = box23860_18_gram27_run0 := by decide +kernel

private def box23860_18_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram27_run0.bind (run row23860Orientation.signs 32 0xa395a543a2439043a395a5439543604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043))).map Grid.toRows)
private def box23860_18_gram27_run32 : Option (Grid 12) := box23860_18_gram27_run32Rows.map Grid.ofRows
private theorem box23860_18_gram27_run32_eq : (box23860_18_gram27_run0.bind (run row23860Orientation.signs 32 0xa395a543a2439043a395a5439543604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043)) = box23860_18_gram27_run32 := by decide +kernel

private def box23860_18_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram27_run32.bind (run row23860Orientation.signs 7 0xa395a543a2439043a395a5439543))).map Grid.toRows)
private def box23860_18_gram27_run64 : Option (Grid 12) := box23860_18_gram27_run64Rows.map Grid.ofRows
private theorem box23860_18_gram27_run64_eq : (box23860_18_gram27_run32.bind (run row23860Orientation.signs 7 0xa395a543a2439043a395a5439543)) = box23860_18_gram27_run64 := by decide +kernel

private theorem box23860_18_gram27_run : box23860_18_gram23_right.bind (run row23860Orientation.signs 71 0xa395a543a2439043a395a5439543604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a543954390436042703294b064b0b960a3954253a54395439043604294b064b0b9603240a3949043604294b064b04253904394b0b9603240945342534351b051405195315310) = box23860_18_gram27_run64 :=
  run_from_eq row23860Orientation.signs 32 39 0xa395a543a2439043a395a5439543604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a543954390436042703294b064b0b960a3954253a54395439043604294b064b0b9603240a3949043604294b064b04253904394b0b9603240945342534351b051405195315310 box23860_18_gram27_run0_eq (run_from_eq row23860Orientation.signs 32 7 0xa395a543a2439043a395a5439543604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043 box23860_18_gram27_run32_eq (box23860_18_gram27_run64_eq))

private def box23860_18_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram27_run64 0 0 1 11 (74593787878002) false).map Grid.toRows)
private def box23860_18_gram27_left : Option (Grid 12) := box23860_18_gram27_leftRows.map Grid.ofRows
private theorem box23860_18_gram27_left_eq : splitChild? row23860Orientation.signs box23860_18_gram27_run64 0 0 1 11 (74593787878002) false = box23860_18_gram27_left := by decide +kernel

private def box23860_18_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram27_run64 0 0 1 11 (74593787878002) true).map Grid.toRows)
private def box23860_18_gram27_right : Option (Grid 12) := box23860_18_gram27_rightRows.map Grid.ofRows
private theorem box23860_18_gram27_right_eq : splitChild? row23860Orientation.signs box23860_18_gram27_run64 0 0 1 11 (74593787878002) true = box23860_18_gram27_right := by decide +kernel

private def box23860_18_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram27_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a87585b4ba84a543843294b0ba90b96082a7a895a395a87598b34253a5439543a2439043a07260424351405194b064b0b9603240425354b1b351b051))).map Grid.toRows)
private def box23860_18_gram28_run0 : Option (Grid 12) := box23860_18_gram28_run0Rows.map Grid.ofRows
private theorem box23860_18_gram28_run0_eq : (box23860_18_gram27_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a87585b4ba84a543843294b0ba90b96082a7a895a395a87598b34253a5439543a2439043a07260424351405194b064b0b9603240425354b1b351b051)) = box23860_18_gram28_run0 := by decide +kernel

private theorem box23860_18_gram28_run : box23860_18_gram27_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a87585b4ba84a543843294b0ba90b96082a7a895a395a87598b34253a5439543a2439043a07260424351405194b064b0b9603240425354b1b351b051) = box23860_18_gram28_run0 :=
  box23860_18_gram28_run0_eq

def box23860_18_gram28 : Tree 12 := .close 32 0x43a9a3b8a87585b4ba84a543843294b0ba90b96082a7a895a395a87598b34253a5439543a2439043a07260424351405194b064b0b9603240425354b1b351b051
private theorem box23860_18_gram28_checked : box23860_18_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram27_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram28_run (by decide +kernel)

private def box23860_18_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram27_right.bind (run row23860Orientation.signs 32 0x439797a473a4a39494a374a397539543a3727532743294b0b960324074a943a9a3b873b897a573a5b795a395a87597534253a5439543a24390436042753294b064b0ba90b9603240a3b897a573a5a895a395a87598b34253a54395439043a0726042753270324351405194b064b0b960ba403240a39573854253a5439543a243a043a07285b154b1b351b05194b0b960))).map Grid.toRows)
private def box23860_18_gram29_run0 : Option (Grid 12) := box23860_18_gram29_run0Rows.map Grid.ofRows
private theorem box23860_18_gram29_run0_eq : (box23860_18_gram27_right.bind (run row23860Orientation.signs 32 0x439797a473a4a39494a374a397539543a3727532743294b0b960324074a943a9a3b873b897a573a5b795a395a87597534253a5439543a24390436042753294b064b0ba90b9603240a3b897a573a5a895a395a87598b34253a54395439043a0726042753270324351405194b064b0b960ba403240a39573854253a5439543a243a043a07285b154b1b351b05194b0b960)) = box23860_18_gram29_run0 := by decide +kernel

private def box23860_18_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram29_run0.bind (run row23860Orientation.signs 32 0x439797a473a4a39494a374a397539543a3727532743294b0b960324074a943a9a3b873b897a573a5b795a395a87597534253a5439543a24390436042753294b064b0ba90b9603240a3b897a573a5a895))).map Grid.toRows)
private def box23860_18_gram29_run32 : Option (Grid 12) := box23860_18_gram29_run32Rows.map Grid.ofRows
private theorem box23860_18_gram29_run32_eq : (box23860_18_gram29_run0.bind (run row23860Orientation.signs 32 0x439797a473a4a39494a374a397539543a3727532743294b0b960324074a943a9a3b873b897a573a5b795a395a87597534253a5439543a24390436042753294b064b0ba90b9603240a3b897a573a5a895)) = box23860_18_gram29_run32 := by decide +kernel

private def box23860_18_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram29_run32.bind (run row23860Orientation.signs 8 0x439797a473a4a39494a374a397539543))).map Grid.toRows)
private def box23860_18_gram29_run64 : Option (Grid 12) := box23860_18_gram29_run64Rows.map Grid.ofRows
private theorem box23860_18_gram29_run64_eq : (box23860_18_gram29_run32.bind (run row23860Orientation.signs 8 0x439797a473a4a39494a374a397539543)) = box23860_18_gram29_run64 := by decide +kernel

private theorem box23860_18_gram29_run : box23860_18_gram27_right.bind (run row23860Orientation.signs 72 0x439797a473a4a39494a374a397539543a3727532743294b0b960324074a943a9a3b873b897a573a5b795a395a87597534253a5439543a24390436042753294b064b0ba90b9603240a3b897a573a5a895a395a87598b34253a54395439043a0726042753270324351405194b064b0b960ba403240a39573854253a5439543a243a043a07285b154b1b351b05194b0b960) = box23860_18_gram29_run64 :=
  run_from_eq row23860Orientation.signs 32 40 0x439797a473a4a39494a374a397539543a3727532743294b0b960324074a943a9a3b873b897a573a5b795a395a87597534253a5439543a24390436042753294b064b0ba90b9603240a3b897a573a5a895a395a87598b34253a54395439043a0726042753270324351405194b064b0b960ba403240a39573854253a5439543a243a043a07285b154b1b351b05194b0b960 box23860_18_gram29_run0_eq (run_from_eq row23860Orientation.signs 32 8 0x439797a473a4a39494a374a397539543a3727532743294b0b960324074a943a9a3b873b897a573a5b795a395a87597534253a5439543a24390436042753294b064b0ba90b9603240a3b897a573a5a895 box23860_18_gram29_run32_eq (box23860_18_gram29_run64_eq))

def box23860_18_gram29 : Tree 12 := .close 72 0x439797a473a4a39494a374a397539543a3727532743294b0b960324074a943a9a3b873b897a573a5b795a395a87597534253a5439543a24390436042753294b064b0ba90b9603240a3b897a573a5a895a395a87598b34253a54395439043a0726042753270324351405194b064b0b960ba403240a39573854253a5439543a243a043a07285b154b1b351b05194b0b960
private theorem box23860_18_gram29_checked : box23860_18_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram27_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram29_run (by decide +kernel)

def box23860_18_gram27 : Tree 12 := .split 71 0xa395a543a2439043a395a5439543604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a54395439043604294b064b0b960a395a543954390436042703294b064b0b960a3954253a54395439043604294b064b0b9603240a3949043604294b064b04253904394b0b9603240945342534351b051405195315310 1 11 (74593787878002) box23860_18_gram28 box23860_18_gram29
private theorem box23860_18_gram27_checked : box23860_18_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram23_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram27_run box23860_18_gram27_left_eq box23860_18_gram27_right_eq box23860_18_gram28_checked box23860_18_gram29_checked

def box23860_18_gram23 : Tree 12 := .split 5 0x91b0b960a5b454b1b051 0 5 (197042188847184) box23860_18_gram24 box23860_18_gram27
private theorem box23860_18_gram23_checked : box23860_18_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram22_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram23_run box23860_18_gram23_left_eq box23860_18_gram23_right_eq box23860_18_gram24_checked box23860_18_gram27_checked

private def box23860_18_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram22_right.bind (run row23860Orientation.signs 2 0x405154b1))).map Grid.toRows)
private def box23860_18_gram30_run0 : Option (Grid 12) := box23860_18_gram30_run0Rows.map Grid.ofRows
private theorem box23860_18_gram30_run0_eq : (box23860_18_gram22_right.bind (run row23860Orientation.signs 2 0x405154b1)) = box23860_18_gram30_run0 := by decide +kernel

private theorem box23860_18_gram30_run : box23860_18_gram22_right.bind (run row23860Orientation.signs 2 0x405154b1) = box23860_18_gram30_run0 :=
  box23860_18_gram30_run0_eq

private def box23860_18_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram30_run0 0 0 0 5 (197042188847184) false).map Grid.toRows)
private def box23860_18_gram30_left : Option (Grid 12) := box23860_18_gram30_leftRows.map Grid.ofRows
private theorem box23860_18_gram30_left_eq : splitChild? row23860Orientation.signs box23860_18_gram30_run0 0 0 0 5 (197042188847184) false = box23860_18_gram30_left := by decide +kernel

private def box23860_18_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram30_run0 0 0 0 5 (197042188847184) true).map Grid.toRows)
private def box23860_18_gram30_right : Option (Grid 12) := box23860_18_gram30_rightRows.map Grid.ofRows
private theorem box23860_18_gram30_right_eq : splitChild? row23860Orientation.signs box23860_18_gram30_run0 0 0 0 5 (197042188847184) true = box23860_18_gram30_right := by decide +kernel

private def box23860_18_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram30_left.bind (run row23860Orientation.signs 7 0xa541a14360524351405165405310))).map Grid.toRows)
private def box23860_18_gram31_run0 : Option (Grid 12) := box23860_18_gram31_run0Rows.map Grid.ofRows
private theorem box23860_18_gram31_run0_eq : (box23860_18_gram30_left.bind (run row23860Orientation.signs 7 0xa541a14360524351405165405310)) = box23860_18_gram31_run0 := by decide +kernel

private theorem box23860_18_gram31_run : box23860_18_gram30_left.bind (run row23860Orientation.signs 7 0xa541a14360524351405165405310) = box23860_18_gram31_run0 :=
  box23860_18_gram31_run0_eq

private def box23860_18_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram31_run0 0 0 1 11 (85988539214910) false).map Grid.toRows)
private def box23860_18_gram31_left : Option (Grid 12) := box23860_18_gram31_leftRows.map Grid.ofRows
private theorem box23860_18_gram31_left_eq : splitChild? row23860Orientation.signs box23860_18_gram31_run0 0 0 1 11 (85988539214910) false = box23860_18_gram31_left := by decide +kernel

private def box23860_18_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram31_run0 0 0 1 11 (85988539214910) true).map Grid.toRows)
private def box23860_18_gram31_right : Option (Grid 12) := box23860_18_gram31_rightRows.map Grid.ofRows
private theorem box23860_18_gram31_right_eq : splitChild? row23860Orientation.signs box23860_18_gram31_run0 0 0 1 11 (85988539214910) true = box23860_18_gram31_right := by decide +kernel

private def box23860_18_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram31_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543954394b0ba90b960ba40a3b943a9a3b8a895a87598b3a54395439043a072604294b064b094a0ba90b960ba40a3b9a0b9a2439043a072604294b064b0b960ba40a3954253a5439543a2439043a07270526042753294b064b0b960a3957385a5439543a2436042753294b064b0b9603240a3957385a543954390436042753294b064b0b960a395a3944253a543954390436042703294b064b03240a3944253904343514051953194b091b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_18_gram32_run0 : Option (Grid 12) := box23860_18_gram32_run0Rows.map Grid.ofRows
private theorem box23860_18_gram32_run0_eq : (box23860_18_gram31_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543954394b0ba90b960ba40a3b943a9a3b8a895a87598b3a54395439043a072604294b064b094a0ba90b960ba40a3b9a0b9a2439043a072604294b064b0b960ba40a3954253a5439543a2439043a07270526042753294b064b0b960a3957385a5439543a2436042753294b064b0b9603240a3957385a543954390436042753294b064b0b960a395a3944253a543954390436042703294b064b03240a3944253904343514051953194b091b0b9603240b3107385425385b154b1b051)) = box23860_18_gram32_run0 := by decide +kernel

private def box23860_18_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram32_run0.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543954394b0ba90b960ba40a3b943a9a3b8a895a87598b3a54395439043a072604294b064b094a0ba90b960ba40a3b9a0b9a2439043a072604294b064b0b960ba40a3954253a5439543a2439043a07270526042753294b064b0b960a3957385a5439543a2436042753294b064b0b9603240a3957385a54395439043))).map Grid.toRows)
private def box23860_18_gram32_run32 : Option (Grid 12) := box23860_18_gram32_run32Rows.map Grid.ofRows
private theorem box23860_18_gram32_run32_eq : (box23860_18_gram32_run0.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543954394b0ba90b960ba40a3b943a9a3b8a895a87598b3a54395439043a072604294b064b094a0ba90b960ba40a3b9a0b9a2439043a072604294b064b0b960ba40a3954253a5439543a2439043a07270526042753294b064b0b960a3957385a5439543a2436042753294b064b0b9603240a3957385a54395439043)) = box23860_18_gram32_run32 := by decide +kernel

private def box23860_18_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram32_run32.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543954394b0ba90b960ba40a3b943a9a3b8a895a87598b3a54395439043a072604294b064b094a0ba90b960ba40a3b9a0b9a2439043a072604294b0))).map Grid.toRows)
private def box23860_18_gram32_run64 : Option (Grid 12) := box23860_18_gram32_run64Rows.map Grid.ofRows
private theorem box23860_18_gram32_run64_eq : (box23860_18_gram32_run32.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543954394b0ba90b960ba40a3b943a9a3b8a895a87598b3a54395439043a072604294b064b094a0ba90b960ba40a3b9a0b9a2439043a072604294b0)) = box23860_18_gram32_run64 := by decide +kernel

private def box23860_18_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram32_run64.bind (run row23860Orientation.signs 2 0x43a9a3b8))).map Grid.toRows)
private def box23860_18_gram32_run96 : Option (Grid 12) := box23860_18_gram32_run96Rows.map Grid.ofRows
private theorem box23860_18_gram32_run96_eq : (box23860_18_gram32_run64.bind (run row23860Orientation.signs 2 0x43a9a3b8)) = box23860_18_gram32_run96 := by decide +kernel

private theorem box23860_18_gram32_run : box23860_18_gram31_left.bind (run row23860Orientation.signs 98 0x43a9a3b8a895a875a543954394b0ba90b960ba40a3b943a9a3b8a895a87598b3a54395439043a072604294b064b094a0ba90b960ba40a3b9a0b9a2439043a072604294b064b0b960ba40a3954253a5439543a2439043a07270526042753294b064b0b960a3957385a5439543a2436042753294b064b0b9603240a3957385a543954390436042753294b064b0b960a395a3944253a543954390436042703294b064b03240a3944253904343514051953194b091b0b9603240b3107385425385b154b1b051) = box23860_18_gram32_run96 :=
  run_from_eq row23860Orientation.signs 32 66 0x43a9a3b8a895a875a543954394b0ba90b960ba40a3b943a9a3b8a895a87598b3a54395439043a072604294b064b094a0ba90b960ba40a3b9a0b9a2439043a072604294b064b0b960ba40a3954253a5439543a2439043a07270526042753294b064b0b960a3957385a5439543a2436042753294b064b0b9603240a3957385a543954390436042753294b064b0b960a395a3944253a543954390436042703294b064b03240a3944253904343514051953194b091b0b9603240b3107385425385b154b1b051 box23860_18_gram32_run0_eq (run_from_eq row23860Orientation.signs 32 34 0x43a9a3b8a895a875a543954394b0ba90b960ba40a3b943a9a3b8a895a87598b3a54395439043a072604294b064b094a0ba90b960ba40a3b9a0b9a2439043a072604294b064b0b960ba40a3954253a5439543a2439043a07270526042753294b064b0b960a3957385a5439543a2436042753294b064b0b9603240a3957385a54395439043 box23860_18_gram32_run32_eq (run_from_eq row23860Orientation.signs 32 2 0x43a9a3b8a895a875a543954394b0ba90b960ba40a3b943a9a3b8a895a87598b3a54395439043a072604294b064b094a0ba90b960ba40a3b9a0b9a2439043a072604294b0 box23860_18_gram32_run64_eq (box23860_18_gram32_run96_eq)))

def box23860_18_gram32 : Tree 12 := .close 98 0x43a9a3b8a895a875a543954394b0ba90b960ba40a3b943a9a3b8a895a87598b3a54395439043a072604294b064b094a0ba90b960ba40a3b9a0b9a2439043a072604294b064b0b960ba40a3954253a5439543a2439043a07270526042753294b064b0b960a3957385a5439543a2436042753294b064b0b9603240a3957385a543954390436042753294b064b0b960a395a3944253a543954390436042703294b064b03240a3944253904343514051953194b091b0b9603240b3107385425385b154b1b051
private theorem box23860_18_gram32_checked : box23860_18_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram31_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram32_run (by decide +kernel)

private def box23860_18_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram31_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5437532ba403240a3b9a0b943a9a3b8a895a875a543a0727532ba40a3b9a0b998b3a243a072ba40a395a543a243a072a395a543a243a395a5433240a3954253a543a394954394b0703243514051953191b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_18_gram33_run0 : Option (Grid 12) := box23860_18_gram33_run0Rows.map Grid.ofRows
private theorem box23860_18_gram33_run0_eq : (box23860_18_gram31_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5437532ba403240a3b9a0b943a9a3b8a895a875a543a0727532ba40a3b9a0b998b3a243a072ba40a395a543a243a072a395a543a243a395a5433240a3954253a543a394954394b0703243514051953191b0b9603240b3107385425385b154b1b051)) = box23860_18_gram33_run0 := by decide +kernel

private def box23860_18_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram33_run0.bind (run row23860Orientation.signs 21 0x43a9a3b8a895a875a5437532ba403240a3b9a0b943a9a3b8a895a875a543a0727532ba40a3b9a0b998b3))).map Grid.toRows)
private def box23860_18_gram33_run32 : Option (Grid 12) := box23860_18_gram33_run32Rows.map Grid.ofRows
private theorem box23860_18_gram33_run32_eq : (box23860_18_gram33_run0.bind (run row23860Orientation.signs 21 0x43a9a3b8a895a875a5437532ba403240a3b9a0b943a9a3b8a895a875a543a0727532ba40a3b9a0b998b3)) = box23860_18_gram33_run32 := by decide +kernel

private theorem box23860_18_gram33_run : box23860_18_gram31_right.bind (run row23860Orientation.signs 53 0x43a9a3b8a895a875a5437532ba403240a3b9a0b943a9a3b8a895a875a543a0727532ba40a3b9a0b998b3a243a072ba40a395a543a243a072a395a543a243a395a5433240a3954253a543a394954394b0703243514051953191b0b9603240b3107385425385b154b1b051) = box23860_18_gram33_run32 :=
  run_from_eq row23860Orientation.signs 32 21 0x43a9a3b8a895a875a5437532ba403240a3b9a0b943a9a3b8a895a875a543a0727532ba40a3b9a0b998b3a243a072ba40a395a543a243a072a395a543a243a395a5433240a3954253a543a394954394b0703243514051953191b0b9603240b3107385425385b154b1b051 box23860_18_gram33_run0_eq (box23860_18_gram33_run32_eq)

def box23860_18_gram33 : Tree 12 := .close 53 0x43a9a3b8a895a875a5437532ba403240a3b9a0b943a9a3b8a895a875a543a0727532ba40a3b9a0b998b3a243a072ba40a395a543a243a072a395a543a243a395a5433240a3954253a543a394954394b0703243514051953191b0b9603240b3107385425385b154b1b051
private theorem box23860_18_gram33_checked : box23860_18_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram31_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram33_run (by decide +kernel)

def box23860_18_gram31 : Tree 12 := .split 7 0xa541a14360524351405165405310 1 11 (85988539214910) box23860_18_gram32 box23860_18_gram33
private theorem box23860_18_gram31_checked : box23860_18_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram30_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram31_run box23860_18_gram31_left_eq box23860_18_gram31_right_eq box23860_18_gram32_checked box23860_18_gram33_checked

private def box23860_18_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram30_right.bind (run row23860Orientation.signs 12 0xa243a37232404253a54132107385a1434351405121505310))).map Grid.toRows)
private def box23860_18_gram34_run0 : Option (Grid 12) := box23860_18_gram34_run0Rows.map Grid.ofRows
private theorem box23860_18_gram34_run0_eq : (box23860_18_gram30_right.bind (run row23860Orientation.signs 12 0xa243a37232404253a54132107385a1434351405121505310)) = box23860_18_gram34_run0 := by decide +kernel

private theorem box23860_18_gram34_run : box23860_18_gram30_right.bind (run row23860Orientation.signs 12 0xa243a37232404253a54132107385a1434351405121505310) = box23860_18_gram34_run0 :=
  box23860_18_gram34_run0_eq

private def box23860_18_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram34_run0 0 0 1 11 (85988539214910) false).map Grid.toRows)
private def box23860_18_gram34_left : Option (Grid 12) := box23860_18_gram34_leftRows.map Grid.ofRows
private theorem box23860_18_gram34_left_eq : splitChild? row23860Orientation.signs box23860_18_gram34_run0 0 0 1 11 (85988539214910) false = box23860_18_gram34_left := by decide +kernel

private def box23860_18_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram34_run0 0 0 1 11 (85988539214910) true).map Grid.toRows)
private def box23860_18_gram34_right : Option (Grid 12) := box23860_18_gram34_rightRows.map Grid.ofRows
private theorem box23860_18_gram34_right_eq : splitChild? row23860Orientation.signs box23860_18_gram34_run0 0 0 1 11 (85988539214910) true = box23860_18_gram34_right := by decide +kernel

private def box23860_18_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram34_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a54394b0b960ba40a3b8a895a395a87598b3a54395439043a072604294b064b0b960ba40a395a543a243a0439043a0726042a3954253a5439543a2437032ba4194b064b0b9603240a39494534253604243514051953194b064b091b0b9603240425385b154b1b351b051))).map Grid.toRows)
private def box23860_18_gram35_run0 : Option (Grid 12) := box23860_18_gram35_run0Rows.map Grid.ofRows
private theorem box23860_18_gram35_run0_eq : (box23860_18_gram34_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a54394b0b960ba40a3b8a895a395a87598b3a54395439043a072604294b064b0b960ba40a395a543a243a0439043a0726042a3954253a5439543a2437032ba4194b064b0b9603240a39494534253604243514051953194b064b091b0b9603240425385b154b1b351b051)) = box23860_18_gram35_run0 := by decide +kernel

private def box23860_18_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram35_run0.bind (run row23860Orientation.signs 24 0x43a9a3b8a875a54394b0b960ba40a3b8a895a395a87598b3a54395439043a072604294b064b0b960ba40a395a543a243))).map Grid.toRows)
private def box23860_18_gram35_run32 : Option (Grid 12) := box23860_18_gram35_run32Rows.map Grid.ofRows
private theorem box23860_18_gram35_run32_eq : (box23860_18_gram35_run0.bind (run row23860Orientation.signs 24 0x43a9a3b8a875a54394b0b960ba40a3b8a895a395a87598b3a54395439043a072604294b064b0b960ba40a395a543a243)) = box23860_18_gram35_run32 := by decide +kernel

private theorem box23860_18_gram35_run : box23860_18_gram34_left.bind (run row23860Orientation.signs 56 0x43a9a3b8a875a54394b0b960ba40a3b8a895a395a87598b3a54395439043a072604294b064b0b960ba40a395a543a243a0439043a0726042a3954253a5439543a2437032ba4194b064b0b9603240a39494534253604243514051953194b064b091b0b9603240425385b154b1b351b051) = box23860_18_gram35_run32 :=
  run_from_eq row23860Orientation.signs 32 24 0x43a9a3b8a875a54394b0b960ba40a3b8a895a395a87598b3a54395439043a072604294b064b0b960ba40a395a543a243a0439043a0726042a3954253a5439543a2437032ba4194b064b0b9603240a39494534253604243514051953194b064b091b0b9603240425385b154b1b351b051 box23860_18_gram35_run0_eq (box23860_18_gram35_run32_eq)

def box23860_18_gram35 : Tree 12 := .close 56 0x43a9a3b8a875a54394b0b960ba40a3b8a895a395a87598b3a54395439043a072604294b064b0b960ba40a395a543a243a0439043a0726042a3954253a5439543a2437032ba4194b064b0b9603240a39494534253604243514051953194b064b091b0b9603240425385b154b1b351b051
private theorem box23860_18_gram35_checked : box23860_18_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram34_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram35_run (by decide +kernel)

private def box23860_18_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram34_right.bind (run row23860Orientation.signs 32 0x403143a9a3b8a875a54394b0b960ba40a3b9a3b8a895a87598b3a54395439043a072604294b064b0b960ba40a395a094a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043a372604294b064b0b960324073854253a2439043a37260427532703243514051953194b064b091b0b9603240425385b154b140b1b351b051))).map Grid.toRows)
private def box23860_18_gram36_run0 : Option (Grid 12) := box23860_18_gram36_run0Rows.map Grid.ofRows
private theorem box23860_18_gram36_run0_eq : (box23860_18_gram34_right.bind (run row23860Orientation.signs 32 0x403143a9a3b8a875a54394b0b960ba40a3b9a3b8a895a87598b3a54395439043a072604294b064b0b960ba40a395a094a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043a372604294b064b0b960324073854253a2439043a37260427532703243514051953194b064b091b0b9603240425385b154b140b1b351b051)) = box23860_18_gram36_run0 := by decide +kernel

private def box23860_18_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram36_run0.bind (run row23860Orientation.signs 32 0x403143a9a3b8a875a54394b0b960ba40a3b9a3b8a895a87598b3a54395439043a072604294b064b0b960ba40a395a094a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043604294b064b0b9603240a395))).map Grid.toRows)
private def box23860_18_gram36_run32 : Option (Grid 12) := box23860_18_gram36_run32Rows.map Grid.ofRows
private theorem box23860_18_gram36_run32_eq : (box23860_18_gram36_run0.bind (run row23860Orientation.signs 32 0x403143a9a3b8a875a54394b0b960ba40a3b9a3b8a895a87598b3a54395439043a072604294b064b0b960ba40a395a094a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043604294b064b0b9603240a395)) = box23860_18_gram36_run32 := by decide +kernel

private def box23860_18_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram36_run32.bind (run row23860Orientation.signs 14 0x403143a9a3b8a875a54394b0b960ba40a3b9a3b8a895a87598b3a543))).map Grid.toRows)
private def box23860_18_gram36_run64 : Option (Grid 12) := box23860_18_gram36_run64Rows.map Grid.ofRows
private theorem box23860_18_gram36_run64_eq : (box23860_18_gram36_run32.bind (run row23860Orientation.signs 14 0x403143a9a3b8a875a54394b0b960ba40a3b9a3b8a895a87598b3a543)) = box23860_18_gram36_run64 := by decide +kernel

private theorem box23860_18_gram36_run : box23860_18_gram34_right.bind (run row23860Orientation.signs 78 0x403143a9a3b8a875a54394b0b960ba40a3b9a3b8a895a87598b3a54395439043a072604294b064b0b960ba40a395a094a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043a372604294b064b0b960324073854253a2439043a37260427532703243514051953194b064b091b0b9603240425385b154b140b1b351b051) = box23860_18_gram36_run64 :=
  run_from_eq row23860Orientation.signs 32 46 0x403143a9a3b8a875a54394b0b960ba40a3b9a3b8a895a87598b3a54395439043a072604294b064b0b960ba40a395a094a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043a372604294b064b0b960324073854253a2439043a37260427532703243514051953194b064b091b0b9603240425385b154b140b1b351b051 box23860_18_gram36_run0_eq (run_from_eq row23860Orientation.signs 32 14 0x403143a9a3b8a875a54394b0b960ba40a3b9a3b8a895a87598b3a54395439043a072604294b064b0b960ba40a395a094a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043604294b064b0b9603240a395 box23860_18_gram36_run32_eq (box23860_18_gram36_run64_eq))

def box23860_18_gram36 : Tree 12 := .close 78 0x403143a9a3b8a875a54394b0b960ba40a3b9a3b8a895a87598b3a54395439043a072604294b064b0b960ba40a395a094a5439543a243a0439043a072604294b064b0b960a3954253a5439543a2439043604294b064b0b9603240a3954253a54395439043a372604294b064b0b960324073854253a2439043a37260427532703243514051953194b064b091b0b9603240425385b154b140b1b351b051
private theorem box23860_18_gram36_checked : box23860_18_gram36.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram34_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram36_run (by decide +kernel)

def box23860_18_gram34 : Tree 12 := .split 12 0xa243a37232404253a54132107385a1434351405121505310 1 11 (85988539214910) box23860_18_gram35 box23860_18_gram36
private theorem box23860_18_gram34_checked : box23860_18_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram30_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram34_run box23860_18_gram34_left_eq box23860_18_gram34_right_eq box23860_18_gram35_checked box23860_18_gram36_checked

def box23860_18_gram30 : Tree 12 := .split 2 0x405154b1 0 5 (197042188847184) box23860_18_gram31 box23860_18_gram34
private theorem box23860_18_gram30_checked : box23860_18_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram22_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram30_run box23860_18_gram30_left_eq box23860_18_gram30_right_eq box23860_18_gram31_checked box23860_18_gram34_checked

def box23860_18_gram22 : Tree 12 := .split 1 0x9530 1 11 (80291163546456) box23860_18_gram23 box23860_18_gram30
theorem box23860_18_gram22_checked : box23860_18_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram22_run box23860_18_gram22_left_eq box23860_18_gram22_right_eq box23860_18_gram23_checked box23860_18_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
