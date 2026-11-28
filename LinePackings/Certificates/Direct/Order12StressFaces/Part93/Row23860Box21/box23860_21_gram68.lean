module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.Bounds

/-! # Gram checks for row 23860 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_21_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram67_left.bind (run row23860Orientation.signs 2 0x845154b1))).map Grid.toRows)
private def box23860_21_gram68_run0 : Option (Grid 12) := box23860_21_gram68_run0Rows.map Grid.ofRows
private theorem box23860_21_gram68_run0_eq : (box23860_21_gram67_left.bind (run row23860Orientation.signs 2 0x845154b1)) = box23860_21_gram68_run0 := by decide +kernel

private theorem box23860_21_gram68_run : box23860_21_gram67_left.bind (run row23860Orientation.signs 2 0x845154b1) = box23860_21_gram68_run0 :=
  box23860_21_gram68_run0_eq

private def box23860_21_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram68_run0 0 0 0 5 (197609677516302) false).map Grid.toRows)
private def box23860_21_gram68_left : Option (Grid 12) := box23860_21_gram68_leftRows.map Grid.ofRows
private theorem box23860_21_gram68_left_eq : splitChild? row23860Orientation.signs box23860_21_gram68_run0 0 0 0 5 (197609677516302) false = box23860_21_gram68_left := by decide +kernel

private def box23860_21_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram68_run0 0 0 0 5 (197609677516302) true).map Grid.toRows)
private def box23860_21_gram68_right : Option (Grid 12) := box23860_21_gram68_rightRows.map Grid.ofRows
private theorem box23860_21_gram68_right_eq : splitChild? row23860Orientation.signs box23860_21_gram68_run0 0 0 0 5 (197609677516302) true = box23860_21_gram68_right := by decide +kernel

private def box23860_21_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram68_left.bind (run row23860Orientation.signs 9 0xa5413210a143605243514051215065405310))).map Grid.toRows)
private def box23860_21_gram69_run0 : Option (Grid 12) := box23860_21_gram69_run0Rows.map Grid.ofRows
private theorem box23860_21_gram69_run0_eq : (box23860_21_gram68_left.bind (run row23860Orientation.signs 9 0xa5413210a143605243514051215065405310)) = box23860_21_gram69_run0 := by decide +kernel

private theorem box23860_21_gram69_run : box23860_21_gram68_left.bind (run row23860Orientation.signs 9 0xa5413210a143605243514051215065405310) = box23860_21_gram69_run0 :=
  box23860_21_gram69_run0_eq

private def box23860_21_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram69_run0 0 0 1 11 (97799132797678) false).map Grid.toRows)
private def box23860_21_gram69_left : Option (Grid 12) := box23860_21_gram69_leftRows.map Grid.ofRows
private theorem box23860_21_gram69_left_eq : splitChild? row23860Orientation.signs box23860_21_gram69_run0 0 0 1 11 (97799132797678) false = box23860_21_gram69_left := by decide +kernel

private def box23860_21_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram69_run0 0 0 1 11 (97799132797678) true).map Grid.toRows)
private def box23860_21_gram69_right : Option (Grid 12) := box23860_21_gram69_rightRows.map Grid.ofRows
private theorem box23860_21_gram69_right_eq : splitChild? row23860Orientation.signs box23860_21_gram69_run0 0 0 1 11 (97799132797678) true = box23860_21_gram69_right := by decide +kernel

private def box23860_21_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram69_left.bind (run row23860Orientation.signs 32 0xa243a072a3944253a243a043a0b194b0b960ba4032408430a1b4a3948253a072604294b064b0b960ba404253a243a07270526042753270323240738580b4a394ba644253a04343514051954194b064b091b0b96085b184b154b1b051))).map Grid.toRows)
private def box23860_21_gram70_run0 : Option (Grid 12) := box23860_21_gram70_run0Rows.map Grid.ofRows
private theorem box23860_21_gram70_run0_eq : (box23860_21_gram69_left.bind (run row23860Orientation.signs 32 0xa243a072a3944253a243a043a0b194b0b960ba4032408430a1b4a3948253a072604294b064b0b960ba404253a243a07270526042753270323240738580b4a394ba644253a04343514051954194b064b091b0b96085b184b154b1b051)) = box23860_21_gram70_run0 := by decide +kernel

private def box23860_21_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram70_run0.bind (run row23860Orientation.signs 14 0xa243a072a3944253a243a043a0b194b0b960ba4032408430a1b4a394))).map Grid.toRows)
private def box23860_21_gram70_run32 : Option (Grid 12) := box23860_21_gram70_run32Rows.map Grid.ofRows
private theorem box23860_21_gram70_run32_eq : (box23860_21_gram70_run0.bind (run row23860Orientation.signs 14 0xa243a072a3944253a243a043a0b194b0b960ba4032408430a1b4a394)) = box23860_21_gram70_run32 := by decide +kernel

private theorem box23860_21_gram70_run : box23860_21_gram69_left.bind (run row23860Orientation.signs 46 0xa243a072a3944253a243a043a0b194b0b960ba4032408430a1b4a3948253a072604294b064b0b960ba404253a243a07270526042753270323240738580b4a394ba644253a04343514051954194b064b091b0b96085b184b154b1b051) = box23860_21_gram70_run32 :=
  run_from_eq row23860Orientation.signs 32 14 0xa243a072a3944253a243a043a0b194b0b960ba4032408430a1b4a3948253a072604294b064b0b960ba404253a243a07270526042753270323240738580b4a394ba644253a04343514051954194b064b091b0b96085b184b154b1b051 box23860_21_gram70_run0_eq (box23860_21_gram70_run32_eq)

private def box23860_21_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram70_run32 0 0 0 5 (192488677217066) false).map Grid.toRows)
private def box23860_21_gram70_left : Option (Grid 12) := box23860_21_gram70_leftRows.map Grid.ofRows
private theorem box23860_21_gram70_left_eq : splitChild? row23860Orientation.signs box23860_21_gram70_run32 0 0 0 5 (192488677217066) false = box23860_21_gram70_left := by decide +kernel

private def box23860_21_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram70_run32 0 0 0 5 (192488677217066) true).map Grid.toRows)
private def box23860_21_gram70_right : Option (Grid 12) := box23860_21_gram70_rightRows.map Grid.ofRows
private theorem box23860_21_gram70_right_eq : splitChild? row23860Orientation.signs box23860_21_gram70_run32 0 0 0 5 (192488677217066) true = box23860_21_gram70_right := by decide +kernel

private def box23860_21_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram70_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a543753285b1ba408130a3b9a0b9a395738580b4a5439543a072753294b0b960ba4084303210738580b480536052b3514351b051405121505310))).map Grid.toRows)
private def box23860_21_gram71_run0 : Option (Grid 12) := box23860_21_gram71_run0Rows.map Grid.ofRows
private theorem box23860_21_gram71_run0_eq : (box23860_21_gram70_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a543753285b1ba408130a3b9a0b9a395738580b4a5439543a072753294b0b960ba4084303210738580b480536052b3514351b051405121505310)) = box23860_21_gram71_run0 := by decide +kernel

private def box23860_21_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram71_run0.bind (run row23860Orientation.signs 2 0x43a9a3b8))).map Grid.toRows)
private def box23860_21_gram71_run32 : Option (Grid 12) := box23860_21_gram71_run32Rows.map Grid.ofRows
private theorem box23860_21_gram71_run32_eq : (box23860_21_gram71_run0.bind (run row23860Orientation.signs 2 0x43a9a3b8)) = box23860_21_gram71_run32 := by decide +kernel

private theorem box23860_21_gram71_run : box23860_21_gram70_left.bind (run row23860Orientation.signs 34 0x43a9a3b8a895a87598b3a543753285b1ba408130a3b9a0b9a395738580b4a5439543a072753294b0b960ba4084303210738580b480536052b3514351b051405121505310) = box23860_21_gram71_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x43a9a3b8a895a87598b3a543753285b1ba408130a3b9a0b9a395738580b4a5439543a072753294b0b960ba4084303210738580b480536052b3514351b051405121505310 box23860_21_gram71_run0_eq (box23860_21_gram71_run32_eq)

def box23860_21_gram71 : Tree 12 := .close 34 0x43a9a3b8a895a87598b3a543753285b1ba408130a3b9a0b9a395738580b4a5439543a072753294b0b960ba4084303210738580b480536052b3514351b051405121505310
private theorem box23860_21_gram71_checked : box23860_21_gram71.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram70_left = true :=
  Tree.checkToFrom_close_eq box23860_21_gram71_run (by decide +kernel)

private def box23860_21_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram70_right.bind (run row23860Orientation.signs 32 0xa385a87585b4a364a693a543843243515341543142313240843063a943a9a3b882a7a895a395a87598b382b3a5439543a24385b1a6b094b0b960ba4063408130a3b9a0b9a087a895a395a87580b498b38153a54395439043604285b194b064b0b960ba4032408430a0b9a39580b4425381538053a5439543a07260428432b3514351b251b051405195312150ba405310))).map Grid.toRows)
private def box23860_21_gram72_run0 : Option (Grid 12) := box23860_21_gram72_run0Rows.map Grid.ofRows
private theorem box23860_21_gram72_run0_eq : (box23860_21_gram70_right.bind (run row23860Orientation.signs 32 0xa385a87585b4a364a693a543843243515341543142313240843063a943a9a3b882a7a895a395a87598b382b3a5439543a24385b1a6b094b0b960ba4063408130a3b9a0b9a087a895a395a87580b498b38153a54395439043604285b194b064b0b960ba4032408430a0b9a39580b4425381538053a5439543a07260428432b3514351b251b051405195312150ba405310)) = box23860_21_gram72_run0 := by decide +kernel

private def box23860_21_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram72_run0.bind (run row23860Orientation.signs 32 0xa385a87585b4a364a693a543843243515341543142313240843063a943a9a3b882a7a895a395a87598b382b3a5439543a24385b1a6b094b0b960ba4063408130a3b9a0b9a087a895a395a87580b498b3))).map Grid.toRows)
private def box23860_21_gram72_run32 : Option (Grid 12) := box23860_21_gram72_run32Rows.map Grid.ofRows
private theorem box23860_21_gram72_run32_eq : (box23860_21_gram72_run0.bind (run row23860Orientation.signs 32 0xa385a87585b4a364a693a543843243515341543142313240843063a943a9a3b882a7a895a395a87598b382b3a5439543a24385b1a6b094b0b960ba4063408130a3b9a0b9a087a895a395a87580b498b3)) = box23860_21_gram72_run32 := by decide +kernel

private def box23860_21_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram72_run32.bind (run row23860Orientation.signs 8 0xa385a87585b4a364a693a54384324351))).map Grid.toRows)
private def box23860_21_gram72_run64 : Option (Grid 12) := box23860_21_gram72_run64Rows.map Grid.ofRows
private theorem box23860_21_gram72_run64_eq : (box23860_21_gram72_run32.bind (run row23860Orientation.signs 8 0xa385a87585b4a364a693a54384324351)) = box23860_21_gram72_run64 := by decide +kernel

private theorem box23860_21_gram72_run : box23860_21_gram70_right.bind (run row23860Orientation.signs 72 0xa385a87585b4a364a693a543843243515341543142313240843063a943a9a3b882a7a895a395a87598b382b3a5439543a24385b1a6b094b0b960ba4063408130a3b9a0b9a087a895a395a87580b498b38153a54395439043604285b194b064b0b960ba4032408430a0b9a39580b4425381538053a5439543a07260428432b3514351b251b051405195312150ba405310) = box23860_21_gram72_run64 :=
  run_from_eq row23860Orientation.signs 32 40 0xa385a87585b4a364a693a543843243515341543142313240843063a943a9a3b882a7a895a395a87598b382b3a5439543a24385b1a6b094b0b960ba4063408130a3b9a0b9a087a895a395a87580b498b38153a54395439043604285b194b064b0b960ba4032408430a0b9a39580b4425381538053a5439543a07260428432b3514351b251b051405195312150ba405310 box23860_21_gram72_run0_eq (run_from_eq row23860Orientation.signs 32 8 0xa385a87585b4a364a693a543843243515341543142313240843063a943a9a3b882a7a895a395a87598b382b3a5439543a24385b1a6b094b0b960ba4063408130a3b9a0b9a087a895a395a87580b498b3 box23860_21_gram72_run32_eq (box23860_21_gram72_run64_eq))

def box23860_21_gram72 : Tree 12 := .close 72 0xa385a87585b4a364a693a543843243515341543142313240843063a943a9a3b882a7a895a395a87598b382b3a5439543a24385b1a6b094b0b960ba4063408130a3b9a0b9a087a895a395a87580b498b38153a54395439043604285b194b064b0b960ba4032408430a0b9a39580b4425381538053a5439543a07260428432b3514351b251b051405195312150ba405310
private theorem box23860_21_gram72_checked : box23860_21_gram72.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram70_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram72_run (by decide +kernel)

def box23860_21_gram70 : Tree 12 := .split 46 0xa243a072a3944253a243a043a0b194b0b960ba4032408430a1b4a3948253a072604294b064b0b960ba404253a243a07270526042753270323240738580b4a394ba644253a04343514051954194b064b091b0b96085b184b154b1b051 0 5 (192488677217066) box23860_21_gram71 box23860_21_gram72
private theorem box23860_21_gram70_checked : box23860_21_gram70.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram69_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram70_run box23860_21_gram70_left_eq box23860_21_gram70_right_eq box23860_21_gram71_checked box23860_21_gram72_checked

private def box23860_21_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram69_right.bind (run row23860Orientation.signs 32 0xb09880a770a6a07698a5a895a87576a4a06480b395a3a6939863a643a5436043763286b1b9a043606130a3b9a0b963a9a3b8957697a5a895a87598b3a5439543904376a275326541a6b061b0b9a094a0ba90a690ba40a3b9a3b873a5a875a543a243a043a072b960ba407420a3b9a3b8a8754253a543a243a043a0726042ba406340a2403240a3b9a0b9a396a07264b0a690b960ba40a640a0b9a243a07260427532ba40a3944253a243a07294b064b0b9606340324080b4a3944253a24360427032954194b0b9603240a394425360424351405194b091b0b960b31061b57385425385b154b1b051))).map Grid.toRows)
private def box23860_21_gram73_run0 : Option (Grid 12) := box23860_21_gram73_run0Rows.map Grid.ofRows
private theorem box23860_21_gram73_run0_eq : (box23860_21_gram69_right.bind (run row23860Orientation.signs 32 0xb09880a770a6a07698a5a895a87576a4a06480b395a3a6939863a643a5436043763286b1b9a043606130a3b9a0b963a9a3b8957697a5a895a87598b3a5439543904376a275326541a6b061b0b9a094a0ba90a690ba40a3b9a3b873a5a875a543a243a043a072b960ba407420a3b9a3b8a8754253a543a243a043a0726042ba406340a2403240a3b9a0b9a396a07264b0a690b960ba40a640a0b9a243a07260427532ba40a3944253a243a07294b064b0b9606340324080b4a3944253a24360427032954194b0b9603240a394425360424351405194b091b0b960b31061b57385425385b154b1b051)) = box23860_21_gram73_run0 := by decide +kernel

private def box23860_21_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram73_run0.bind (run row23860Orientation.signs 32 0xb09880a770a6a07698a5a895a87576a4a06480b395a3a6939863a643a5436043763286b1b9a043606130a3b9a0b963a9a3b8957697a5a895a87598b3a5439543904376a275326541a6b061b0b9a094a0ba90a690ba40a3b9a3b873a5a875a543a243a043a072b960ba407420a3b9a3b8a8754253a543a243a043a0726042ba406340a2403240a3b9a0b9a396a07264b0a690b960ba40a640a0b9a243a07260427532ba40a3944253))).map Grid.toRows)
private def box23860_21_gram73_run32 : Option (Grid 12) := box23860_21_gram73_run32Rows.map Grid.ofRows
private theorem box23860_21_gram73_run32_eq : (box23860_21_gram73_run0.bind (run row23860Orientation.signs 32 0xb09880a770a6a07698a5a895a87576a4a06480b395a3a6939863a643a5436043763286b1b9a043606130a3b9a0b963a9a3b8957697a5a895a87598b3a5439543904376a275326541a6b061b0b9a094a0ba90a690ba40a3b9a3b873a5a875a543a243a043a072b960ba407420a3b9a3b8a8754253a543a243a043a0726042ba406340a2403240a3b9a0b9a396a07264b0a690b960ba40a640a0b9a243a07260427532ba40a3944253)) = box23860_21_gram73_run32 := by decide +kernel

private def box23860_21_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram73_run32.bind (run row23860Orientation.signs 32 0xb09880a770a6a07698a5a895a87576a4a06480b395a3a6939863a643a5436043763286b1b9a043606130a3b9a0b963a9a3b8957697a5a895a87598b3a5439543904376a275326541a6b061b0b9a094a0ba90a690ba40a3b9a3b873a5a875a543a243a043a072b960))).map Grid.toRows)
private def box23860_21_gram73_run64 : Option (Grid 12) := box23860_21_gram73_run64Rows.map Grid.ofRows
private theorem box23860_21_gram73_run64_eq : (box23860_21_gram73_run32.bind (run row23860Orientation.signs 32 0xb09880a770a6a07698a5a895a87576a4a06480b395a3a6939863a643a5436043763286b1b9a043606130a3b9a0b963a9a3b8957697a5a895a87598b3a5439543904376a275326541a6b061b0b9a094a0ba90a690ba40a3b9a3b873a5a875a543a243a043a072b960)) = box23860_21_gram73_run64 := by decide +kernel

private def box23860_21_gram73_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram73_run64.bind (run row23860Orientation.signs 20 0xb09880a770a6a07698a5a895a87576a4a06480b395a3a6939863a643a5436043763286b1b9a04360))).map Grid.toRows)
private def box23860_21_gram73_run96 : Option (Grid 12) := box23860_21_gram73_run96Rows.map Grid.ofRows
private theorem box23860_21_gram73_run96_eq : (box23860_21_gram73_run64.bind (run row23860Orientation.signs 20 0xb09880a770a6a07698a5a895a87576a4a06480b395a3a6939863a643a5436043763286b1b9a04360)) = box23860_21_gram73_run96 := by decide +kernel

private theorem box23860_21_gram73_run : box23860_21_gram69_right.bind (run row23860Orientation.signs 116 0xb09880a770a6a07698a5a895a87576a4a06480b395a3a6939863a643a5436043763286b1b9a043606130a3b9a0b963a9a3b8957697a5a895a87598b3a5439543904376a275326541a6b061b0b9a094a0ba90a690ba40a3b9a3b873a5a875a543a243a043a072b960ba407420a3b9a3b8a8754253a543a243a043a0726042ba406340a2403240a3b9a0b9a396a07264b0a690b960ba40a640a0b9a243a07260427532ba40a3944253a243a07294b064b0b9606340324080b4a3944253a24360427032954194b0b9603240a394425360424351405194b091b0b960b31061b57385425385b154b1b051) = box23860_21_gram73_run96 :=
  run_from_eq row23860Orientation.signs 32 84 0xb09880a770a6a07698a5a895a87576a4a06480b395a3a6939863a643a5436043763286b1b9a043606130a3b9a0b963a9a3b8957697a5a895a87598b3a5439543904376a275326541a6b061b0b9a094a0ba90a690ba40a3b9a3b873a5a875a543a243a043a072b960ba407420a3b9a3b8a8754253a543a243a043a0726042ba406340a2403240a3b9a0b9a396a07264b0a690b960ba40a640a0b9a243a07260427532ba40a3944253a243a07294b064b0b9606340324080b4a3944253a24360427032954194b0b9603240a394425360424351405194b091b0b960b31061b57385425385b154b1b051 box23860_21_gram73_run0_eq (run_from_eq row23860Orientation.signs 32 52 0xb09880a770a6a07698a5a895a87576a4a06480b395a3a6939863a643a5436043763286b1b9a043606130a3b9a0b963a9a3b8957697a5a895a87598b3a5439543904376a275326541a6b061b0b9a094a0ba90a690ba40a3b9a3b873a5a875a543a243a043a072b960ba407420a3b9a3b8a8754253a543a243a043a0726042ba406340a2403240a3b9a0b9a396a07264b0a690b960ba40a640a0b9a243a07260427532ba40a3944253 box23860_21_gram73_run32_eq (run_from_eq row23860Orientation.signs 32 20 0xb09880a770a6a07698a5a895a87576a4a06480b395a3a6939863a643a5436043763286b1b9a043606130a3b9a0b963a9a3b8957697a5a895a87598b3a5439543904376a275326541a6b061b0b9a094a0ba90a690ba40a3b9a3b873a5a875a543a243a043a072b960 box23860_21_gram73_run64_eq (box23860_21_gram73_run96_eq)))

def box23860_21_gram73 : Tree 12 := .close 116 0xb09880a770a6a07698a5a895a87576a4a06480b395a3a6939863a643a5436043763286b1b9a043606130a3b9a0b963a9a3b8957697a5a895a87598b3a5439543904376a275326541a6b061b0b9a094a0ba90a690ba40a3b9a3b873a5a875a543a243a043a072b960ba407420a3b9a3b8a8754253a543a243a043a0726042ba406340a2403240a3b9a0b9a396a07264b0a690b960ba40a640a0b9a243a07260427532ba40a3944253a243a07294b064b0b9606340324080b4a3944253a24360427032954194b0b9603240a394425360424351405194b091b0b960b31061b57385425385b154b1b051
private theorem box23860_21_gram73_checked : box23860_21_gram73.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram69_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram73_run (by decide +kernel)

def box23860_21_gram69 : Tree 12 := .split 9 0xa5413210a143605243514051215065405310 1 11 (97799132797678) box23860_21_gram70 box23860_21_gram73
private theorem box23860_21_gram69_checked : box23860_21_gram69.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram68_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram69_run box23860_21_gram69_left_eq box23860_21_gram69_right_eq box23860_21_gram70_checked box23860_21_gram73_checked

private def box23860_21_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram68_right.bind (run row23860Orientation.signs 11 0xa243a372a541324073854253a1434351405195305310))).map Grid.toRows)
private def box23860_21_gram74_run0 : Option (Grid 12) := box23860_21_gram74_run0Rows.map Grid.ofRows
private theorem box23860_21_gram74_run0_eq : (box23860_21_gram68_right.bind (run row23860Orientation.signs 11 0xa243a372a541324073854253a1434351405195305310)) = box23860_21_gram74_run0 := by decide +kernel

private theorem box23860_21_gram74_run : box23860_21_gram68_right.bind (run row23860Orientation.signs 11 0xa243a372a541324073854253a1434351405195305310) = box23860_21_gram74_run0 :=
  box23860_21_gram74_run0_eq

private def box23860_21_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram74_run0 0 0 1 11 (97799132797678) false).map Grid.toRows)
private def box23860_21_gram74_left : Option (Grid 12) := box23860_21_gram74_leftRows.map Grid.ofRows
private theorem box23860_21_gram74_left_eq : splitChild? row23860Orientation.signs box23860_21_gram74_run0 0 0 1 11 (97799132797678) false = box23860_21_gram74_left := by decide +kernel

private def box23860_21_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram74_run0 0 0 1 11 (97799132797678) true).map Grid.toRows)
private def box23860_21_gram74_right : Option (Grid 12) := box23860_21_gram74_rightRows.map Grid.ofRows
private theorem box23860_21_gram74_right_eq : splitChild? row23860Orientation.signs box23860_21_gram74_run0 0 0 1 11 (97799132797678) true = box23860_21_gram74_right := by decide +kernel

private def box23860_21_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram74_left.bind (run row23860Orientation.signs 32 0xa3b963a9a3b8a895a87598b3a543a6b0ba40a3b9a3b8a895a875a543a072b960ba40a3b8a895a87598b3a543a243a043a0726042a3b9a395a543a243ba40a0b9a395a5439543a07294b064b0b960ba40a395a543a243a0726042a3954253a543a395a5439543a243a04385b1a0b194b064b0b960ba403240a39542538153a543a143a0726042a395a5439543a243a372703285b194b0b96032407385ba6442538153a243a3726042753285b143514051953164b091b0b96032404253815385b154b1b351b051))).map Grid.toRows)
private def box23860_21_gram75_run0 : Option (Grid 12) := box23860_21_gram75_run0Rows.map Grid.ofRows
private theorem box23860_21_gram75_run0_eq : (box23860_21_gram74_left.bind (run row23860Orientation.signs 32 0xa3b963a9a3b8a895a87598b3a543a6b0ba40a3b9a3b8a895a875a543a072b960ba40a3b8a895a87598b3a543a243a043a0726042a3b9a395a543a243ba40a0b9a395a5439543a07294b064b0b960ba40a395a543a243a0726042a3954253a543a395a5439543a243a04385b1a0b194b064b0b960ba403240a39542538153a543a143a0726042a395a5439543a243a372703285b194b0b96032407385ba6442538153a243a3726042753285b143514051953164b091b0b96032404253815385b154b1b351b051)) = box23860_21_gram75_run0 := by decide +kernel

private def box23860_21_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram75_run0.bind (run row23860Orientation.signs 32 0xa3b963a9a3b8a895a87598b3a543a6b0ba40a3b9a3b8a895a875a543a072b960ba40a3b8a895a87598b3a543a243a043a0726042a3b9a395a543a243ba40a0b9a395a5439543a07294b064b0b960ba40a395a543a243a0726042a3954253a543a395a5439543a243a04385b1a0b194b064b0b960ba403240a39542538153a543a143a0726042))).map Grid.toRows)
private def box23860_21_gram75_run32 : Option (Grid 12) := box23860_21_gram75_run32Rows.map Grid.ofRows
private theorem box23860_21_gram75_run32_eq : (box23860_21_gram75_run0.bind (run row23860Orientation.signs 32 0xa3b963a9a3b8a895a87598b3a543a6b0ba40a3b9a3b8a895a875a543a072b960ba40a3b8a895a87598b3a543a243a043a0726042a3b9a395a543a243ba40a0b9a395a5439543a07294b064b0b960ba40a395a543a243a0726042a3954253a543a395a5439543a243a04385b1a0b194b064b0b960ba403240a39542538153a543a143a0726042)) = box23860_21_gram75_run32 := by decide +kernel

private def box23860_21_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram75_run32.bind (run row23860Orientation.signs 32 0xa3b963a9a3b8a895a87598b3a543a6b0ba40a3b9a3b8a895a875a543a072b960ba40a3b8a895a87598b3a543a243a043a0726042a3b9a395a543a243ba40a0b9a395a5439543))).map Grid.toRows)
private def box23860_21_gram75_run64 : Option (Grid 12) := box23860_21_gram75_run64Rows.map Grid.ofRows
private theorem box23860_21_gram75_run64_eq : (box23860_21_gram75_run32.bind (run row23860Orientation.signs 32 0xa3b963a9a3b8a895a87598b3a543a6b0ba40a3b9a3b8a895a875a543a072b960ba40a3b8a895a87598b3a543a243a043a0726042a3b9a395a543a243ba40a0b9a395a5439543)) = box23860_21_gram75_run64 := by decide +kernel

private def box23860_21_gram75_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram75_run64.bind (run row23860Orientation.signs 3 0xa3b963a9a3b8))).map Grid.toRows)
private def box23860_21_gram75_run96 : Option (Grid 12) := box23860_21_gram75_run96Rows.map Grid.ofRows
private theorem box23860_21_gram75_run96_eq : (box23860_21_gram75_run64.bind (run row23860Orientation.signs 3 0xa3b963a9a3b8)) = box23860_21_gram75_run96 := by decide +kernel

private theorem box23860_21_gram75_run : box23860_21_gram74_left.bind (run row23860Orientation.signs 99 0xa3b963a9a3b8a895a87598b3a543a6b0ba40a3b9a3b8a895a875a543a072b960ba40a3b8a895a87598b3a543a243a043a0726042a3b9a395a543a243ba40a0b9a395a5439543a07294b064b0b960ba40a395a543a243a0726042a3954253a543a395a5439543a243a04385b1a0b194b064b0b960ba403240a39542538153a543a143a0726042a395a5439543a243a372703285b194b0b96032407385ba6442538153a243a3726042753285b143514051953164b091b0b96032404253815385b154b1b351b051) = box23860_21_gram75_run96 :=
  run_from_eq row23860Orientation.signs 32 67 0xa3b963a9a3b8a895a87598b3a543a6b0ba40a3b9a3b8a895a875a543a072b960ba40a3b8a895a87598b3a543a243a043a0726042a3b9a395a543a243ba40a0b9a395a5439543a07294b064b0b960ba40a395a543a243a0726042a3954253a543a395a5439543a243a04385b1a0b194b064b0b960ba403240a39542538153a543a143a0726042a395a5439543a243a372703285b194b0b96032407385ba6442538153a243a3726042753285b143514051953164b091b0b96032404253815385b154b1b351b051 box23860_21_gram75_run0_eq (run_from_eq row23860Orientation.signs 32 35 0xa3b963a9a3b8a895a87598b3a543a6b0ba40a3b9a3b8a895a875a543a072b960ba40a3b8a895a87598b3a543a243a043a0726042a3b9a395a543a243ba40a0b9a395a5439543a07294b064b0b960ba40a395a543a243a0726042a3954253a543a395a5439543a243a04385b1a0b194b064b0b960ba403240a39542538153a543a143a0726042 box23860_21_gram75_run32_eq (run_from_eq row23860Orientation.signs 32 3 0xa3b963a9a3b8a895a87598b3a543a6b0ba40a3b9a3b8a895a875a543a072b960ba40a3b8a895a87598b3a543a243a043a0726042a3b9a395a543a243ba40a0b9a395a5439543 box23860_21_gram75_run64_eq (box23860_21_gram75_run96_eq)))

private def box23860_21_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram75_run96 0 0 0 5 (202730677815538) false).map Grid.toRows)
private def box23860_21_gram75_left : Option (Grid 12) := box23860_21_gram75_leftRows.map Grid.ofRows
private theorem box23860_21_gram75_left_eq : splitChild? row23860Orientation.signs box23860_21_gram75_run96 0 0 0 5 (202730677815538) false = box23860_21_gram75_left := by decide +kernel

private def box23860_21_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram75_run96 0 0 0 5 (202730677815538) true).map Grid.toRows)
private def box23860_21_gram75_right : Option (Grid 12) := box23860_21_gram75_rightRows.map Grid.ofRows
private theorem box23860_21_gram75_right_eq : splitChild? row23860Orientation.signs box23860_21_gram75_run96 0 0 0 5 (202730677815538) true = box23860_21_gram75_right := by decide +kernel

private def box23860_21_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram75_left.bind (run row23860Orientation.signs 18 0xa364a69364b06340a3b963a9a3b8a895a87598b3a5436052b3514351b051405165405310))).map Grid.toRows)
private def box23860_21_gram76_run0 : Option (Grid 12) := box23860_21_gram76_run0Rows.map Grid.ofRows
private theorem box23860_21_gram76_run0_eq : (box23860_21_gram75_left.bind (run row23860Orientation.signs 18 0xa364a69364b06340a3b963a9a3b8a895a87598b3a5436052b3514351b051405165405310)) = box23860_21_gram76_run0 := by decide +kernel

private theorem box23860_21_gram76_run : box23860_21_gram75_left.bind (run row23860Orientation.signs 18 0xa364a69364b06340a3b963a9a3b8a895a87598b3a5436052b3514351b051405165405310) = box23860_21_gram76_run0 :=
  box23860_21_gram76_run0_eq

def box23860_21_gram76 : Tree 12 := .close 18 0xa364a69364b06340a3b963a9a3b8a895a87598b3a5436052b3514351b051405165405310
private theorem box23860_21_gram76_checked : box23860_21_gram76.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram75_left = true :=
  Tree.checkToFrom_close_eq box23860_21_gram76_run (by decide +kernel)

private def box23860_21_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram75_right.bind (run row23860Orientation.signs 20 0xb362324063a943a9a3b8a895a87598b385b34253a643a5436342b3514351b251405194b021505310))).map Grid.toRows)
private def box23860_21_gram77_run0 : Option (Grid 12) := box23860_21_gram77_run0Rows.map Grid.ofRows
private theorem box23860_21_gram77_run0_eq : (box23860_21_gram75_right.bind (run row23860Orientation.signs 20 0xb362324063a943a9a3b8a895a87598b385b34253a643a5436342b3514351b251405194b021505310)) = box23860_21_gram77_run0 := by decide +kernel

private theorem box23860_21_gram77_run : box23860_21_gram75_right.bind (run row23860Orientation.signs 20 0xb362324063a943a9a3b8a895a87598b385b34253a643a5436342b3514351b251405194b021505310) = box23860_21_gram77_run0 :=
  box23860_21_gram77_run0_eq

def box23860_21_gram77 : Tree 12 := .close 20 0xb362324063a943a9a3b8a895a87598b385b34253a643a5436342b3514351b251405194b021505310
private theorem box23860_21_gram77_checked : box23860_21_gram77.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram75_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram77_run (by decide +kernel)

def box23860_21_gram75 : Tree 12 := .split 99 0xa3b963a9a3b8a895a87598b3a543a6b0ba40a3b9a3b8a895a875a543a072b960ba40a3b8a895a87598b3a543a243a043a0726042a3b9a395a543a243ba40a0b9a395a5439543a07294b064b0b960ba40a395a543a243a0726042a3954253a543a395a5439543a243a04385b1a0b194b064b0b960ba403240a39542538153a543a143a0726042a395a5439543a243a372703285b194b0b96032407385ba6442538153a243a3726042753285b143514051953164b091b0b96032404253815385b154b1b351b051 0 5 (202730677815538) box23860_21_gram76 box23860_21_gram77
private theorem box23860_21_gram75_checked : box23860_21_gram75.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram74_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram75_run box23860_21_gram75_left_eq box23860_21_gram75_right_eq box23860_21_gram76_checked box23860_21_gram77_checked

private def box23860_21_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram74_right.bind (run row23860Orientation.signs 32 0x613063a9a3b8a895a875a643a5436043a3b963a9a3b8a895a875a5439543a6b0b9a094a0ba40a3b9a3b8a895a875a543a043a07285b1ba40a3b9a3b8a8758153a543a243a043a0726042ba406340a3b9a0b9a395a543a243a07264b061b0b960ba403240a0b9a3954253a543a243a072ba40a395a09498b3a543a243a043a395a543a0727032a3957385a5439543a243a3726042753285b194b0b96032404253a243a372604243514051953191b0b960324061b5425354b1b351b051))).map Grid.toRows)
private def box23860_21_gram78_run0 : Option (Grid 12) := box23860_21_gram78_run0Rows.map Grid.ofRows
private theorem box23860_21_gram78_run0_eq : (box23860_21_gram74_right.bind (run row23860Orientation.signs 32 0x613063a9a3b8a895a875a643a5436043a3b963a9a3b8a895a875a5439543a6b0b9a094a0ba40a3b9a3b8a895a875a543a043a07285b1ba40a3b9a3b8a8758153a543a243a043a0726042ba406340a3b9a0b9a395a543a243a07264b061b0b960ba403240a0b9a3954253a543a243a072ba40a395a09498b3a543a243a043a395a543a0727032a3957385a5439543a243a3726042753285b194b0b96032404253a243a372604243514051953191b0b960324061b5425354b1b351b051)) = box23860_21_gram78_run0 := by decide +kernel

private def box23860_21_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram78_run0.bind (run row23860Orientation.signs 32 0x613063a9a3b8a895a875a643a5436043a3b963a9a3b8a895a875a5439543a6b0b9a094a0ba40a3b9a3b8a895a875a543a043a07285b1ba40a3b9a3b8a8758153a543a243a043a0726042ba406340a3b9a0b9a395a543a243a07264b061b0b960ba403240a0b9a3954253a543a243a072ba40a395a09498b3a543a243))).map Grid.toRows)
private def box23860_21_gram78_run32 : Option (Grid 12) := box23860_21_gram78_run32Rows.map Grid.ofRows
private theorem box23860_21_gram78_run32_eq : (box23860_21_gram78_run0.bind (run row23860Orientation.signs 32 0x613063a9a3b8a895a875a643a5436043a3b963a9a3b8a895a875a5439543a6b0b9a094a0ba40a3b9a3b8a895a875a543a043a07285b1ba40a3b9a3b8a8758153a543a243a043a0726042ba406340a3b9a0b9a395a543a243a07264b061b0b960ba403240a0b9a3954253a543a243a072ba40a395a09498b3a543a243)) = box23860_21_gram78_run32 := by decide +kernel

private def box23860_21_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram78_run32.bind (run row23860Orientation.signs 30 0x613063a9a3b8a895a875a643a5436043a3b963a9a3b8a895a875a5439543a6b0b9a094a0ba40a3b9a3b8a895a875a543a043a07285b1ba40a3b9a3b8))).map Grid.toRows)
private def box23860_21_gram78_run64 : Option (Grid 12) := box23860_21_gram78_run64Rows.map Grid.ofRows
private theorem box23860_21_gram78_run64_eq : (box23860_21_gram78_run32.bind (run row23860Orientation.signs 30 0x613063a9a3b8a895a875a643a5436043a3b963a9a3b8a895a875a5439543a6b0b9a094a0ba40a3b9a3b8a895a875a543a043a07285b1ba40a3b9a3b8)) = box23860_21_gram78_run64 := by decide +kernel

private theorem box23860_21_gram78_run : box23860_21_gram74_right.bind (run row23860Orientation.signs 94 0x613063a9a3b8a895a875a643a5436043a3b963a9a3b8a895a875a5439543a6b0b9a094a0ba40a3b9a3b8a895a875a543a043a07285b1ba40a3b9a3b8a8758153a543a243a043a0726042ba406340a3b9a0b9a395a543a243a07264b061b0b960ba403240a0b9a3954253a543a243a072ba40a395a09498b3a543a243a043a395a543a0727032a3957385a5439543a243a3726042753285b194b0b96032404253a243a372604243514051953191b0b960324061b5425354b1b351b051) = box23860_21_gram78_run64 :=
  run_from_eq row23860Orientation.signs 32 62 0x613063a9a3b8a895a875a643a5436043a3b963a9a3b8a895a875a5439543a6b0b9a094a0ba40a3b9a3b8a895a875a543a043a07285b1ba40a3b9a3b8a8758153a543a243a043a0726042ba406340a3b9a0b9a395a543a243a07264b061b0b960ba403240a0b9a3954253a543a243a072ba40a395a09498b3a543a243a043a395a543a0727032a3957385a5439543a243a3726042753285b194b0b96032404253a243a372604243514051953191b0b960324061b5425354b1b351b051 box23860_21_gram78_run0_eq (run_from_eq row23860Orientation.signs 32 30 0x613063a9a3b8a895a875a643a5436043a3b963a9a3b8a895a875a5439543a6b0b9a094a0ba40a3b9a3b8a895a875a543a043a07285b1ba40a3b9a3b8a8758153a543a243a043a0726042ba406340a3b9a0b9a395a543a243a07264b061b0b960ba403240a0b9a3954253a543a243a072ba40a395a09498b3a543a243 box23860_21_gram78_run32_eq (box23860_21_gram78_run64_eq))

def box23860_21_gram78 : Tree 12 := .close 94 0x613063a9a3b8a895a875a643a5436043a3b963a9a3b8a895a875a5439543a6b0b9a094a0ba40a3b9a3b8a895a875a543a043a07285b1ba40a3b9a3b8a8758153a543a243a043a0726042ba406340a3b9a0b9a395a543a243a07264b061b0b960ba403240a0b9a3954253a543a243a072ba40a395a09498b3a543a243a043a395a543a0727032a3957385a5439543a243a3726042753285b194b0b96032404253a243a372604243514051953191b0b960324061b5425354b1b351b051
private theorem box23860_21_gram78_checked : box23860_21_gram78.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram74_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram78_run (by decide +kernel)

def box23860_21_gram74 : Tree 12 := .split 11 0xa243a372a541324073854253a1434351405195305310 1 11 (97799132797678) box23860_21_gram75 box23860_21_gram78
private theorem box23860_21_gram74_checked : box23860_21_gram74.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram68_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram74_run box23860_21_gram74_left_eq box23860_21_gram74_right_eq box23860_21_gram75_checked box23860_21_gram78_checked

def box23860_21_gram68 : Tree 12 := .split 2 0x845154b1 0 5 (197609677516302) box23860_21_gram69 box23860_21_gram74
theorem box23860_21_gram68_checked : box23860_21_gram68.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram67_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram68_run box23860_21_gram68_left_eq box23860_21_gram68_right_eq box23860_21_gram69_checked box23860_21_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
