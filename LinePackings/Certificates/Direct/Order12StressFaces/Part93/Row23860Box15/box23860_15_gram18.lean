module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.Bounds

/-! # Gram checks for row 23860 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram6_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
private def box23860_15_gram18_run0 : Option (Grid 12) := box23860_15_gram18_run0Rows.map Grid.ofRows
private theorem box23860_15_gram18_run0_eq : (box23860_15_gram6_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_15_gram18_run0 := by decide +kernel

private theorem box23860_15_gram18_run : box23860_15_gram6_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_15_gram18_run0 :=
  box23860_15_gram18_run0_eq

private def box23860_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram18_run0 0 0 1 11 (79518198899637) false).map Grid.toRows)
private def box23860_15_gram18_left : Option (Grid 12) := box23860_15_gram18_leftRows.map Grid.ofRows
private theorem box23860_15_gram18_left_eq : splitChild? row23860Orientation.signs box23860_15_gram18_run0 0 0 1 11 (79518198899637) false = box23860_15_gram18_left := by decide +kernel

private def box23860_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram18_run0 0 0 1 11 (79518198899637) true).map Grid.toRows)
private def box23860_15_gram18_right : Option (Grid 12) := box23860_15_gram18_rightRows.map Grid.ofRows
private theorem box23860_15_gram18_right_eq : splitChild? row23860Orientation.signs box23860_15_gram18_run0 0 0 1 11 (79518198899637) true = box23860_15_gram18_right := by decide +kernel

private def box23860_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram18_left.bind (run row23860Orientation.signs 11 0x32404253324042534351405194b091b0b96054b1b051))).map Grid.toRows)
private def box23860_15_gram19_run0 : Option (Grid 12) := box23860_15_gram19_run0Rows.map Grid.ofRows
private theorem box23860_15_gram19_run0_eq : (box23860_15_gram18_left.bind (run row23860Orientation.signs 11 0x32404253324042534351405194b091b0b96054b1b051)) = box23860_15_gram19_run0 := by decide +kernel

private theorem box23860_15_gram19_run : box23860_15_gram18_left.bind (run row23860Orientation.signs 11 0x32404253324042534351405194b091b0b96054b1b051) = box23860_15_gram19_run0 :=
  box23860_15_gram19_run0_eq

private def box23860_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram19_run0 0 0 0 5 (196473090607114) false).map Grid.toRows)
private def box23860_15_gram19_left : Option (Grid 12) := box23860_15_gram19_leftRows.map Grid.ofRows
private theorem box23860_15_gram19_left_eq : splitChild? row23860Orientation.signs box23860_15_gram19_run0 0 0 0 5 (196473090607114) false = box23860_15_gram19_left := by decide +kernel

private def box23860_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram19_run0 0 0 0 5 (196473090607114) true).map Grid.toRows)
private def box23860_15_gram19_right : Option (Grid 12) := box23860_15_gram19_rightRows.map Grid.ofRows
private theorem box23860_15_gram19_right_eq : splitChild? row23860Orientation.signs box23860_15_gram19_run0 0 0 0 5 (196473090607114) true = box23860_15_gram19_right := by decide +kernel

private def box23860_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram19_left.bind (run row23860Orientation.signs 23 0x904360427532703294b064b0b960604264b04253604264b0324073854253604264b032404351b051405195315310))).map Grid.toRows)
private def box23860_15_gram20_run0 : Option (Grid 12) := box23860_15_gram20_run0Rows.map Grid.ofRows
private theorem box23860_15_gram20_run0_eq : (box23860_15_gram19_left.bind (run row23860Orientation.signs 23 0x904360427532703294b064b0b960604264b04253604264b0324073854253604264b032404351b051405195315310)) = box23860_15_gram20_run0 := by decide +kernel

private theorem box23860_15_gram20_run : box23860_15_gram19_left.bind (run row23860Orientation.signs 23 0x904360427532703294b064b0b960604264b04253604264b0324073854253604264b032404351b051405195315310) = box23860_15_gram20_run0 :=
  box23860_15_gram20_run0_eq

private def box23860_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram20_run0 0 0 1 11 (73735236558985) false).map Grid.toRows)
private def box23860_15_gram20_left : Option (Grid 12) := box23860_15_gram20_leftRows.map Grid.ofRows
private theorem box23860_15_gram20_left_eq : splitChild? row23860Orientation.signs box23860_15_gram20_run0 0 0 1 11 (73735236558985) false = box23860_15_gram20_left := by decide +kernel

private def box23860_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram20_run0 0 0 1 11 (73735236558985) true).map Grid.toRows)
private def box23860_15_gram20_right : Option (Grid 12) := box23860_15_gram20_rightRows.map Grid.ofRows
private theorem box23860_15_gram20_right_eq : splitChild? row23860Orientation.signs box23860_15_gram20_run0 0 0 1 11 (73735236558985) true = box23860_15_gram20_right := by decide +kernel

private def box23860_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram20_left.bind (run row23860Orientation.signs 30 0x74a994a797a49753954394b0b960742074a994a797a497539453425395439043604274324351405194b064b0b960324074207385425385b154b1b051))).map Grid.toRows)
private def box23860_15_gram21_run0 : Option (Grid 12) := box23860_15_gram21_run0Rows.map Grid.ofRows
private theorem box23860_15_gram21_run0_eq : (box23860_15_gram20_left.bind (run row23860Orientation.signs 30 0x74a994a797a49753954394b0b960742074a994a797a497539453425395439043604274324351405194b064b0b960324074207385425385b154b1b051)) = box23860_15_gram21_run0 := by decide +kernel

private theorem box23860_15_gram21_run : box23860_15_gram20_left.bind (run row23860Orientation.signs 30 0x74a994a797a49753954394b0b960742074a994a797a497539453425395439043604274324351405194b064b0b960324074207385425385b154b1b051) = box23860_15_gram21_run0 :=
  box23860_15_gram21_run0_eq

def box23860_15_gram21 : Tree 12 := .close 30 0x74a994a797a49753954394b0b960742074a994a797a497539453425395439043604274324351405194b064b0b960324074207385425385b154b1b051
private theorem box23860_15_gram21_checked : box23860_15_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram21_run (by decide +kernel)

private def box23860_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram20_right.bind (run row23860Orientation.signs 32 0x539795877395738597a498b3975395437342753294b0b960742074a994a7738597a497534253954390436042753294b064b0b9603240742074a9738597a497534253954390436042753274324351405194b064b0b96032407420b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_15_gram22_run0 : Option (Grid 12) := box23860_15_gram22_run0Rows.map Grid.ofRows
private theorem box23860_15_gram22_run0_eq : (box23860_15_gram20_right.bind (run row23860Orientation.signs 32 0x539795877395738597a498b3975395437342753294b0b960742074a994a7738597a497534253954390436042753294b064b0b9603240742074a9738597a497534253954390436042753274324351405194b064b0b96032407420b3107385425385b154b1b051)) = box23860_15_gram22_run0 := by decide +kernel

private def box23860_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram22_run0.bind (run row23860Orientation.signs 19 0x539795877395738597a498b3975395437342753294b0b960742074a994a7738597a497534253))).map Grid.toRows)
private def box23860_15_gram22_run32 : Option (Grid 12) := box23860_15_gram22_run32Rows.map Grid.ofRows
private theorem box23860_15_gram22_run32_eq : (box23860_15_gram22_run0.bind (run row23860Orientation.signs 19 0x539795877395738597a498b3975395437342753294b0b960742074a994a7738597a497534253)) = box23860_15_gram22_run32 := by decide +kernel

private theorem box23860_15_gram22_run : box23860_15_gram20_right.bind (run row23860Orientation.signs 51 0x539795877395738597a498b3975395437342753294b0b960742074a994a7738597a497534253954390436042753294b064b0b9603240742074a9738597a497534253954390436042753274324351405194b064b0b96032407420b3107385425385b154b1b051) = box23860_15_gram22_run32 :=
  run_from_eq row23860Orientation.signs 32 19 0x539795877395738597a498b3975395437342753294b0b960742074a994a7738597a497534253954390436042753294b064b0b9603240742074a9738597a497534253954390436042753274324351405194b064b0b96032407420b3107385425385b154b1b051 box23860_15_gram22_run0_eq (box23860_15_gram22_run32_eq)

def box23860_15_gram22 : Tree 12 := .close 51 0x539795877395738597a498b3975395437342753294b0b960742074a994a7738597a497534253954390436042753294b064b0b9603240742074a9738597a497534253954390436042753274324351405194b064b0b96032407420b3107385425385b154b1b051
private theorem box23860_15_gram22_checked : box23860_15_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram22_run (by decide +kernel)

def box23860_15_gram20 : Tree 12 := .split 23 0x904360427532703294b064b0b960604264b04253604264b0324073854253604264b032404351b051405195315310 1 11 (73735236558985) box23860_15_gram21 box23860_15_gram22
private theorem box23860_15_gram20_checked : box23860_15_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram20_run box23860_15_gram20_left_eq box23860_15_gram20_right_eq box23860_15_gram21_checked box23860_15_gram22_checked

private def box23860_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram19_right.bind (run row23860Orientation.signs 32 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395a8759753a543a2437532ba90b960ba40a0b974a9a3b873b897a573a5a895b795a395a87598b39753a5439543a072604294b064b0ba90b960ba40742097a573a5a3952153a5439543a243a0439043a07260427532703294b064b0b960a395a5439543a2439043604294b064b0b960a3954253a54395439043604294b064b0b9603240a39573854253a54395439043604294b064b0b9603240a394425390436042a54194b064b0b960324094534253a1439043b3514351b0514051953121505310))).map Grid.toRows)
private def box23860_15_gram23_run0 : Option (Grid 12) := box23860_15_gram23_run0Rows.map Grid.ofRows
private theorem box23860_15_gram23_run0_eq : (box23860_15_gram19_right.bind (run row23860Orientation.signs 32 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395a8759753a543a2437532ba90b960ba40a0b974a9a3b873b897a573a5a895b795a395a87598b39753a5439543a072604294b064b0ba90b960ba40742097a573a5a3952153a5439543a243a0439043a07260427532703294b064b0b960a395a5439543a2439043604294b064b0b960a3954253a54395439043604294b064b0b9603240a39573854253a54395439043604294b064b0b9603240a394425390436042a54194b064b0b960324094534253a1439043b3514351b0514051953121505310)) = box23860_15_gram23_run0 := by decide +kernel

private def box23860_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram23_run0.bind (run row23860Orientation.signs 32 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395a8759753a543a2437532ba90b960ba40a0b974a9a3b873b897a573a5a895b795a395a87598b39753a5439543a072604294b064b0ba90b960ba40742097a573a5a3952153a5439543a243a0439043a07260427532703294b064b0b960a395a5439543a2439043604294b064b0b960a3954253a54395439043604294b064b0b960))).map Grid.toRows)
private def box23860_15_gram23_run32 : Option (Grid 12) := box23860_15_gram23_run32Rows.map Grid.ofRows
private theorem box23860_15_gram23_run32_eq : (box23860_15_gram23_run0.bind (run row23860Orientation.signs 32 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395a8759753a543a2437532ba90b960ba40a0b974a9a3b873b897a573a5a895b795a395a87598b39753a5439543a072604294b064b0ba90b960ba40742097a573a5a3952153a5439543a243a0439043a07260427532703294b064b0b960a395a5439543a2439043604294b064b0b960a3954253a54395439043604294b064b0b960)) = box23860_15_gram23_run32 := by decide +kernel

private def box23860_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram23_run32.bind (run row23860Orientation.signs 32 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395a8759753a543a2437532ba90b960ba40a0b974a9a3b873b897a573a5a895b795a395a87598b39753a5439543a072604294b064b0ba90b960ba40742097a573a5))).map Grid.toRows)
private def box23860_15_gram23_run64 : Option (Grid 12) := box23860_15_gram23_run64Rows.map Grid.ofRows
private theorem box23860_15_gram23_run64_eq : (box23860_15_gram23_run32.bind (run row23860Orientation.signs 32 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395a8759753a543a2437532ba90b960ba40a0b974a9a3b873b897a573a5a895b795a395a87598b39753a5439543a072604294b064b0ba90b960ba40742097a573a5)) = box23860_15_gram23_run64 := by decide +kernel

private def box23860_15_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram23_run64.bind (run row23860Orientation.signs 32 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395))).map Grid.toRows)
private def box23860_15_gram23_run96 : Option (Grid 12) := box23860_15_gram23_run96Rows.map Grid.ofRows
private theorem box23860_15_gram23_run96_eq : (box23860_15_gram23_run64.bind (run row23860Orientation.signs 32 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395)) = box23860_15_gram23_run96 := by decide +kernel

private def box23860_15_gram23_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram23_run96.bind (run row23860Orientation.signs 18 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543))).map Grid.toRows)
private def box23860_15_gram23_run128 : Option (Grid 12) := box23860_15_gram23_run128Rows.map Grid.ofRows
private theorem box23860_15_gram23_run128_eq : (box23860_15_gram23_run96.bind (run row23860Orientation.signs 18 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543)) = box23860_15_gram23_run128 := by decide +kernel

private theorem box23860_15_gram23_run : box23860_15_gram19_right.bind (run row23860Orientation.signs 146 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395a8759753a543a2437532ba90b960ba40a0b974a9a3b873b897a573a5a895b795a395a87598b39753a5439543a072604294b064b0ba90b960ba40742097a573a5a3952153a5439543a243a0439043a07260427532703294b064b0b960a395a5439543a2439043604294b064b0b960a3954253a54395439043604294b064b0b9603240a39573854253a54395439043604294b064b0b9603240a394425390436042a54194b064b0b960324094534253a1439043b3514351b0514051953121505310) = box23860_15_gram23_run128 :=
  run_from_eq row23860Orientation.signs 32 114 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395a8759753a543a2437532ba90b960ba40a0b974a9a3b873b897a573a5a895b795a395a87598b39753a5439543a072604294b064b0ba90b960ba40742097a573a5a3952153a5439543a243a0439043a07260427532703294b064b0b960a395a5439543a2439043604294b064b0b960a3954253a54395439043604294b064b0b9603240a39573854253a54395439043604294b064b0b9603240a394425390436042a54194b064b0b960324094534253a1439043b3514351b0514051953121505310 box23860_15_gram23_run0_eq (run_from_eq row23860Orientation.signs 32 82 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395a8759753a543a2437532ba90b960ba40a0b974a9a3b873b897a573a5a895b795a395a87598b39753a5439543a072604294b064b0ba90b960ba40742097a573a5a3952153a5439543a243a0439043a07260427532703294b064b0b960a395a5439543a2439043604294b064b0b960a3954253a54395439043604294b064b0b960 box23860_15_gram23_run32_eq (run_from_eq row23860Orientation.signs 32 50 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395a8759753a543a2437532ba90b960ba40a0b974a9a3b873b897a573a5a895b795a395a87598b39753a5439543a072604294b064b0ba90b960ba40742097a573a5 box23860_15_gram23_run64_eq (run_from_eq row23860Orientation.signs 32 18 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395 box23860_15_gram23_run96_eq (box23860_15_gram23_run128_eq))))

def box23860_15_gram23 : Tree 12 := .close 146 0x7143437273427132324074a943a9a3b873b894a7a895b795a87571b497a498b39753a543954373427532743294b0ba90ba40b94074a9a3b873b894a797a5b795a395a87573a49753a5439043a0727532743274a9a3b873b894a797a573a5a895b795a395a8759753a543a2437532ba90b960ba40a0b974a9a3b873b897a573a5a895b795a395a87598b39753a5439543a072604294b064b0ba90b960ba40742097a573a5a3952153a5439543a243a0439043a07260427532703294b064b0b960a395a5439543a2439043604294b064b0b960a3954253a54395439043604294b064b0b9603240a39573854253a54395439043604294b064b0b9603240a394425390436042a54194b064b0b960324094534253a1439043b3514351b0514051953121505310
private theorem box23860_15_gram23_checked : box23860_15_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram23_run (by decide +kernel)

def box23860_15_gram19 : Tree 12 := .split 11 0x32404253324042534351405194b091b0b96054b1b051 0 5 (196473090607114) box23860_15_gram20 box23860_15_gram23
private theorem box23860_15_gram19_checked : box23860_15_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram19_run box23860_15_gram19_left_eq box23860_15_gram19_right_eq box23860_15_gram20_checked box23860_15_gram23_checked

private def box23860_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram18_right.bind (run row23860Orientation.signs 3 0x7032405154b1))).map Grid.toRows)
private def box23860_15_gram24_run0 : Option (Grid 12) := box23860_15_gram24_run0Rows.map Grid.ofRows
private theorem box23860_15_gram24_run0_eq : (box23860_15_gram18_right.bind (run row23860Orientation.signs 3 0x7032405154b1)) = box23860_15_gram24_run0 := by decide +kernel

private theorem box23860_15_gram24_run : box23860_15_gram18_right.bind (run row23860Orientation.signs 3 0x7032405154b1) = box23860_15_gram24_run0 :=
  box23860_15_gram24_run0_eq

private def box23860_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram24_run0 0 0 0 5 (196473090607114) false).map Grid.toRows)
private def box23860_15_gram24_left : Option (Grid 12) := box23860_15_gram24_leftRows.map Grid.ofRows
private theorem box23860_15_gram24_left_eq : splitChild? row23860Orientation.signs box23860_15_gram24_run0 0 0 0 5 (196473090607114) false = box23860_15_gram24_left := by decide +kernel

private def box23860_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram24_run0 0 0 0 5 (196473090607114) true).map Grid.toRows)
private def box23860_15_gram24_right : Option (Grid 12) := box23860_15_gram24_rightRows.map Grid.ofRows
private theorem box23860_15_gram24_right_eq : splitChild? row23860Orientation.signs box23860_15_gram24_run0 0 0 0 5 (196473090607114) true = box23860_15_gram24_right := by decide +kernel

private def box23860_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram24_left.bind (run row23860Orientation.signs 9 0x705332107385605243514051215065405310))).map Grid.toRows)
private def box23860_15_gram25_run0 : Option (Grid 12) := box23860_15_gram25_run0Rows.map Grid.ofRows
private theorem box23860_15_gram25_run0_eq : (box23860_15_gram24_left.bind (run row23860Orientation.signs 9 0x705332107385605243514051215065405310)) = box23860_15_gram25_run0 := by decide +kernel

private theorem box23860_15_gram25_run : box23860_15_gram24_left.bind (run row23860Orientation.signs 9 0x705332107385605243514051215065405310) = box23860_15_gram25_run0 :=
  box23860_15_gram25_run0_eq

private def box23860_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram25_run0 0 0 1 11 (85301161240289) false).map Grid.toRows)
private def box23860_15_gram25_left : Option (Grid 12) := box23860_15_gram25_leftRows.map Grid.ofRows
private theorem box23860_15_gram25_left_eq : splitChild? row23860Orientation.signs box23860_15_gram25_run0 0 0 1 11 (85301161240289) false = box23860_15_gram25_left := by decide +kernel

private def box23860_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram25_run0 0 0 1 11 (85301161240289) true).map Grid.toRows)
private def box23860_15_gram25_right : Option (Grid 12) := box23860_15_gram25_rightRows.map Grid.ofRows
private theorem box23860_15_gram25_right_eq : splitChild? row23860Orientation.signs box23860_15_gram25_run0 0 0 1 11 (85301161240289) true = box23860_15_gram25_right := by decide +kernel

private def box23860_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram25_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753954394b0b96074a994a7738597a4975395436042753294b064b0b960742074a9738597a49753425395436042753243514051953194b064b091b0b960324074207385425385b154b1b051))).map Grid.toRows)
private def box23860_15_gram26_run0 : Option (Grid 12) := box23860_15_gram26_run0Rows.map Grid.ofRows
private theorem box23860_15_gram26_run0_eq : (box23860_15_gram25_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753954394b0b96074a994a7738597a4975395436042753294b064b0b960742074a9738597a49753425395436042753243514051953194b064b091b0b960324074207385425385b154b1b051)) = box23860_15_gram26_run0 := by decide +kernel

private def box23860_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram26_run0.bind (run row23860Orientation.signs 9 0x74a994a797a49753954394b0b96074a994a7))).map Grid.toRows)
private def box23860_15_gram26_run32 : Option (Grid 12) := box23860_15_gram26_run32Rows.map Grid.ofRows
private theorem box23860_15_gram26_run32_eq : (box23860_15_gram26_run0.bind (run row23860Orientation.signs 9 0x74a994a797a49753954394b0b96074a994a7)) = box23860_15_gram26_run32 := by decide +kernel

private theorem box23860_15_gram26_run : box23860_15_gram25_left.bind (run row23860Orientation.signs 41 0x74a994a797a49753954394b0b96074a994a7738597a4975395436042753294b064b0b960742074a9738597a49753425395436042753243514051953194b064b091b0b960324074207385425385b154b1b051) = box23860_15_gram26_run32 :=
  run_from_eq row23860Orientation.signs 32 9 0x74a994a797a49753954394b0b96074a994a7738597a4975395436042753294b064b0b960742074a9738597a49753425395436042753243514051953194b064b091b0b960324074207385425385b154b1b051 box23860_15_gram26_run0_eq (box23860_15_gram26_run32_eq)

def box23860_15_gram26 : Tree 12 := .close 41 0x74a994a797a49753954394b0b96074a994a7738597a4975395436042753294b064b0b960742074a9738597a49753425395436042753243514051953194b064b091b0b960324074207385425385b154b1b051
private theorem box23860_15_gram26_checked : box23860_15_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram26_run (by decide +kernel)

private def box23860_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram25_right.bind (run row23860Orientation.signs 32 0x539795877395738597a474a994a797a498b3975375323240742074a994a7738597a4975342539543753294b03240742073854253753243514051953191b0b9603240b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_15_gram27_run0 : Option (Grid 12) := box23860_15_gram27_run0Rows.map Grid.ofRows
private theorem box23860_15_gram27_run0_eq : (box23860_15_gram25_right.bind (run row23860Orientation.signs 32 0x539795877395738597a474a994a797a498b3975375323240742074a994a7738597a4975342539543753294b03240742073854253753243514051953191b0b9603240b3107385425385b154b1b051)) = box23860_15_gram27_run0 := by decide +kernel

private def box23860_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram27_run0.bind (run row23860Orientation.signs 7 0x539795877395738597a474a994a7))).map Grid.toRows)
private def box23860_15_gram27_run32 : Option (Grid 12) := box23860_15_gram27_run32Rows.map Grid.ofRows
private theorem box23860_15_gram27_run32_eq : (box23860_15_gram27_run0.bind (run row23860Orientation.signs 7 0x539795877395738597a474a994a7)) = box23860_15_gram27_run32 := by decide +kernel

private theorem box23860_15_gram27_run : box23860_15_gram25_right.bind (run row23860Orientation.signs 39 0x539795877395738597a474a994a797a498b3975375323240742074a994a7738597a4975342539543753294b03240742073854253753243514051953191b0b9603240b3107385425385b154b1b051) = box23860_15_gram27_run32 :=
  run_from_eq row23860Orientation.signs 32 7 0x539795877395738597a474a994a797a498b3975375323240742074a994a7738597a4975342539543753294b03240742073854253753243514051953191b0b9603240b3107385425385b154b1b051 box23860_15_gram27_run0_eq (box23860_15_gram27_run32_eq)

def box23860_15_gram27 : Tree 12 := .close 39 0x539795877395738597a474a994a797a498b3975375323240742074a994a7738597a4975342539543753294b03240742073854253753243514051953191b0b9603240b3107385425385b154b1b051
private theorem box23860_15_gram27_checked : box23860_15_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram27_run (by decide +kernel)

def box23860_15_gram25 : Tree 12 := .split 9 0x705332107385605243514051215065405310 1 11 (85301161240289) box23860_15_gram26 box23860_15_gram27
private theorem box23860_15_gram25_checked : box23860_15_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram25_run box23860_15_gram25_left_eq box23860_15_gram25_right_eq box23860_15_gram26_checked box23860_15_gram27_checked

private def box23860_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram24_right.bind (run row23860Orientation.signs 11 0x32404253a541953191b0b960a1434351b05140515310))).map Grid.toRows)
private def box23860_15_gram28_run0 : Option (Grid 12) := box23860_15_gram28_run0Rows.map Grid.ofRows
private theorem box23860_15_gram28_run0_eq : (box23860_15_gram24_right.bind (run row23860Orientation.signs 11 0x32404253a541953191b0b960a1434351b05140515310)) = box23860_15_gram28_run0 := by decide +kernel

private theorem box23860_15_gram28_run : box23860_15_gram24_right.bind (run row23860Orientation.signs 11 0x32404253a541953191b0b960a1434351b05140515310) = box23860_15_gram28_run0 :=
  box23860_15_gram28_run0_eq

private def box23860_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram28_run0 0 0 1 11 (85301161240289) false).map Grid.toRows)
private def box23860_15_gram28_left : Option (Grid 12) := box23860_15_gram28_leftRows.map Grid.ofRows
private theorem box23860_15_gram28_left_eq : splitChild? row23860Orientation.signs box23860_15_gram28_run0 0 0 1 11 (85301161240289) false = box23860_15_gram28_left := by decide +kernel

private def box23860_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram28_run0 0 0 1 11 (85301161240289) true).map Grid.toRows)
private def box23860_15_gram28_right : Option (Grid 12) := box23860_15_gram28_rightRows.map Grid.ofRows
private theorem box23860_15_gram28_right_eq : splitChild? row23860Orientation.signs box23860_15_gram28_run0 0 0 1 11 (85301161240289) true = box23860_15_gram28_right := by decide +kernel

private def box23860_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram28_left.bind (run row23860Orientation.signs 32 0x403143a9a3b8a895a87598b3a543954394b0b960ba40a395a054a5439543a04390436042ba4194b064b0b960a39494534253a143904360424351405194b064b0b9603240425385b154b1b351b051))).map Grid.toRows)
private def box23860_15_gram29_run0 : Option (Grid 12) := box23860_15_gram29_run0Rows.map Grid.ofRows
private theorem box23860_15_gram29_run0_eq : (box23860_15_gram28_left.bind (run row23860Orientation.signs 32 0x403143a9a3b8a895a87598b3a543954394b0b960ba40a395a054a5439543a04390436042ba4194b064b0b960a39494534253a143904360424351405194b064b0b9603240425385b154b1b351b051)) = box23860_15_gram29_run0 := by decide +kernel

private def box23860_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram29_run0.bind (run row23860Orientation.signs 7 0x403143a9a3b8a895a87598b3a543))).map Grid.toRows)
private def box23860_15_gram29_run32 : Option (Grid 12) := box23860_15_gram29_run32Rows.map Grid.ofRows
private theorem box23860_15_gram29_run32_eq : (box23860_15_gram29_run0.bind (run row23860Orientation.signs 7 0x403143a9a3b8a895a87598b3a543)) = box23860_15_gram29_run32 := by decide +kernel

private theorem box23860_15_gram29_run : box23860_15_gram28_left.bind (run row23860Orientation.signs 39 0x403143a9a3b8a895a87598b3a543954394b0b960ba40a395a054a5439543a04390436042ba4194b064b0b960a39494534253a143904360424351405194b064b0b9603240425385b154b1b351b051) = box23860_15_gram29_run32 :=
  run_from_eq row23860Orientation.signs 32 7 0x403143a9a3b8a895a87598b3a543954394b0b960ba40a395a054a5439543a04390436042ba4194b064b0b960a39494534253a143904360424351405194b064b0b9603240425385b154b1b351b051 box23860_15_gram29_run0_eq (box23860_15_gram29_run32_eq)

def box23860_15_gram29 : Tree 12 := .close 39 0x403143a9a3b8a895a87598b3a543954394b0b960ba40a395a054a5439543a04390436042ba4194b064b0b960a39494534253a143904360424351405194b064b0b9603240425385b154b1b351b051
private theorem box23860_15_gram29_checked : box23860_15_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram29_run (by decide +kernel)

private def box23860_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram28_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543ba40a087a895a395a87580b498b3a5439543a07294b0b9608430a39580b4a5439543a243904360427032ba4194b064b0a3944253904360424351405194b064b0b96032408430738580b44253805385b184b154b140b1b351b051))).map Grid.toRows)
private def box23860_15_gram30_run0 : Option (Grid 12) := box23860_15_gram30_run0Rows.map Grid.ofRows
private theorem box23860_15_gram30_run0_eq : (box23860_15_gram28_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543ba40a087a895a395a87580b498b3a5439543a07294b0b9608430a39580b4a5439543a243904360427032ba4194b064b0a3944253904360424351405194b064b0b96032408430738580b44253805385b184b154b140b1b351b051)) = box23860_15_gram30_run0 := by decide +kernel

private def box23860_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram30_run0.bind (run row23860Orientation.signs 18 0x43a9a3b8a895a875a543ba40a087a895a395a87580b498b3a5439543a07294b0b9608430))).map Grid.toRows)
private def box23860_15_gram30_run32 : Option (Grid 12) := box23860_15_gram30_run32Rows.map Grid.ofRows
private theorem box23860_15_gram30_run32_eq : (box23860_15_gram30_run0.bind (run row23860Orientation.signs 18 0x43a9a3b8a895a875a543ba40a087a895a395a87580b498b3a5439543a07294b0b9608430)) = box23860_15_gram30_run32 := by decide +kernel

private theorem box23860_15_gram30_run : box23860_15_gram28_right.bind (run row23860Orientation.signs 50 0x43a9a3b8a895a875a543ba40a087a895a395a87580b498b3a5439543a07294b0b9608430a39580b4a5439543a243904360427032ba4194b064b0a3944253904360424351405194b064b0b96032408430738580b44253805385b184b154b140b1b351b051) = box23860_15_gram30_run32 :=
  run_from_eq row23860Orientation.signs 32 18 0x43a9a3b8a895a875a543ba40a087a895a395a87580b498b3a5439543a07294b0b9608430a39580b4a5439543a243904360427032ba4194b064b0a3944253904360424351405194b064b0b96032408430738580b44253805385b184b154b140b1b351b051 box23860_15_gram30_run0_eq (box23860_15_gram30_run32_eq)

def box23860_15_gram30 : Tree 12 := .close 50 0x43a9a3b8a895a875a543ba40a087a895a395a87580b498b3a5439543a07294b0b9608430a39580b4a5439543a243904360427032ba4194b064b0a3944253904360424351405194b064b0b96032408430738580b44253805385b184b154b140b1b351b051
private theorem box23860_15_gram30_checked : box23860_15_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram30_run (by decide +kernel)

def box23860_15_gram28 : Tree 12 := .split 11 0x32404253a541953191b0b960a1434351b05140515310 1 11 (85301161240289) box23860_15_gram29 box23860_15_gram30
private theorem box23860_15_gram28_checked : box23860_15_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram28_run box23860_15_gram28_left_eq box23860_15_gram28_right_eq box23860_15_gram29_checked box23860_15_gram30_checked

def box23860_15_gram24 : Tree 12 := .split 3 0x7032405154b1 0 5 (196473090607114) box23860_15_gram25 box23860_15_gram28
private theorem box23860_15_gram24_checked : box23860_15_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram24_run box23860_15_gram24_left_eq box23860_15_gram24_right_eq box23860_15_gram25_checked box23860_15_gram28_checked

def box23860_15_gram18 : Tree 12 := .split 2 0x95305310 1 11 (79518198899637) box23860_15_gram19 box23860_15_gram24
theorem box23860_15_gram18_checked : box23860_15_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram18_run box23860_15_gram18_left_eq box23860_15_gram18_right_eq box23860_15_gram19_checked box23860_15_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
