module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29682 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29682_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29682Pattern row29682Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box29682_11_start : Option (Grid 12) := box29682_11_startRows.map Grid.ofRows
private theorem box29682_11_start_eq : (some (angleStart row29682Pattern row29682Cuts (208590549928640, 208959985835573))) = box29682_11_start := by decide +kernel

private def box29682_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_start.bind (run row29682Orientation.signs 10 0xb6a5a596b69595632130b7a9329795a360a3a470))).map Grid.toRows)
private def box29682_11_gram0_run0 : Option (Grid 12) := box29682_11_gram0_run0Rows.map Grid.ofRows
private theorem box29682_11_gram0_run0_eq : (box29682_11_start.bind (run row29682Orientation.signs 10 0xb6a5a596b69595632130b7a9329795a360a3a470)) = box29682_11_gram0_run0 := by decide +kernel

private theorem box29682_11_gram0_run : box29682_11_start.bind (run row29682Orientation.signs 10 0xb6a5a596b69595632130b7a9329795a360a3a470) = box29682_11_gram0_run0 :=
  box29682_11_gram0_run0_eq

private def box29682_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_11_gram0_run0 0 0 0 6 (104846772805973) false).map Grid.toRows)
private def box29682_11_gram0_left : Option (Grid 12) := box29682_11_gram0_leftRows.map Grid.ofRows
private theorem box29682_11_gram0_left_eq : splitChild? row29682Orientation.signs box29682_11_gram0_run0 0 0 0 6 (104846772805973) false = box29682_11_gram0_left := by decide +kernel

private def box29682_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_11_gram0_run0 0 0 0 6 (104846772805973) true).map Grid.toRows)
private def box29682_11_gram0_right : Option (Grid 12) := box29682_11_gram0_rightRows.map Grid.ofRows
private theorem box29682_11_gram0_right_eq : splitChild? row29682Orientation.signs box29682_11_gram0_run0 0 0 0 6 (104846772805973) true = box29682_11_gram0_right := by decide +kernel

private def box29682_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_gram0_left.bind (run row29682Orientation.signs 1 0xa063))).map Grid.toRows)
private def box29682_11_gram1_run0 : Option (Grid 12) := box29682_11_gram1_run0Rows.map Grid.ofRows
private theorem box29682_11_gram1_run0_eq : (box29682_11_gram0_left.bind (run row29682Orientation.signs 1 0xa063)) = box29682_11_gram1_run0 := by decide +kernel

private theorem box29682_11_gram1_run : box29682_11_gram0_left.bind (run row29682Orientation.signs 1 0xa063) = box29682_11_gram1_run0 :=
  box29682_11_gram1_run0_eq

private def box29682_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_11_gram1_run0 0 0 0 6 (68265267474020) false).map Grid.toRows)
private def box29682_11_gram1_left : Option (Grid 12) := box29682_11_gram1_leftRows.map Grid.ofRows
private theorem box29682_11_gram1_left_eq : splitChild? row29682Orientation.signs box29682_11_gram1_run0 0 0 0 6 (68265267474020) false = box29682_11_gram1_left := by decide +kernel

private def box29682_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_11_gram1_run0 0 0 0 6 (68265267474020) true).map Grid.toRows)
private def box29682_11_gram1_right : Option (Grid 12) := box29682_11_gram1_rightRows.map Grid.ofRows
private theorem box29682_11_gram1_right_eq : splitChild? row29682Orientation.signs box29682_11_gram1_run0 0 0 0 6 (68265267474020) true = box29682_11_gram1_right := by decide +kernel

private def box29682_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130))).map Grid.toRows)
private def box29682_11_gram2_run0 : Option (Grid 12) := box29682_11_gram2_run0Rows.map Grid.ofRows
private theorem box29682_11_gram2_run0_eq : (box29682_11_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130)) = box29682_11_gram2_run0 := by decide +kernel

private theorem box29682_11_gram2_run : box29682_11_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130) = box29682_11_gram2_run0 :=
  box29682_11_gram2_run0_eq

def box29682_11_gram2 : Tree 12 := .close 8 0x1082807280627062872176a021606130
private theorem box29682_11_gram2_checked : box29682_11_gram2.checkToFrom row29682Orientation.signs (fun _ => false) box29682_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box29682_11_gram2_run (by decide +kernel)

private def box29682_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_gram1_right.bind (run row29682Orientation.signs 32 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a2635063867287428361506175418160321085ba94b8429798a6549671866185a8637692a87286728742645181602130321085ba94b8429798a683a692a6a863a2637692b4a054a0a8608360b082a872987286728072874283612130321094b8429792a6a26398b28392809298722130321094b8b29892a6a263987297a0b4a094a064a0a470876021307620321042a792a68076b0a58563a263b092706276a09486a276a09390638392987276a087602130321064a790a6a0635063506176a0216061307620))).map Grid.toRows)
private def box29682_11_gram3_run0 : Option (Grid 12) := box29682_11_gram3_run0Rows.map Grid.ofRows
private theorem box29682_11_gram3_run0_eq : (box29682_11_gram1_right.bind (run row29682Orientation.signs 32 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a2635063867287428361506175418160321085ba94b8429798a6549671866185a8637692a87286728742645181602130321085ba94b8429798a683a692a6a863a2637692b4a054a0a8608360b082a872987286728072874283612130321094b8429792a6a26398b28392809298722130321094b8b29892a6a263987297a0b4a094a064a0a470876021307620321042a792a68076b0a58563a263b092706276a09486a276a09390638392987276a087602130321064a790a6a0635063506176a0216061307620)) = box29682_11_gram3_run0 := by decide +kernel

private def box29682_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_gram3_run0.bind (run row29682Orientation.signs 32 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a2635063867287428361506175418160321085ba94b8429798a6549671866185a8637692a87286728742645181602130321085ba94b8429798a683a692a6a863a2637692b4a054a0a8608360b082a872987286728072874283612130321094b8429792a6a26398b28392809298722130321094b8b29892a6a263987297a0b4a094a064a0a470))).map Grid.toRows)
private def box29682_11_gram3_run32 : Option (Grid 12) := box29682_11_gram3_run32Rows.map Grid.ofRows
private theorem box29682_11_gram3_run32_eq : (box29682_11_gram3_run0.bind (run row29682Orientation.signs 32 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a2635063867287428361506175418160321085ba94b8429798a6549671866185a8637692a87286728742645181602130321085ba94b8429798a683a692a6a863a2637692b4a054a0a8608360b082a872987286728072874283612130321094b8429792a6a26398b28392809298722130321094b8b29892a6a263987297a0b4a094a064a0a470)) = box29682_11_gram3_run32 := by decide +kernel

private def box29682_11_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_gram3_run32.bind (run row29682Orientation.signs 32 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a2635063867287428361506175418160321085ba94b8429798a6549671866185a8637692a87286728742645181602130321085ba94b8429798a683a692a6a863a2637692b4a0))).map Grid.toRows)
private def box29682_11_gram3_run64 : Option (Grid 12) := box29682_11_gram3_run64Rows.map Grid.ofRows
private theorem box29682_11_gram3_run64_eq : (box29682_11_gram3_run32.bind (run row29682Orientation.signs 32 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a2635063867287428361506175418160321085ba94b8429798a6549671866185a8637692a87286728742645181602130321085ba94b8429798a683a692a6a863a2637692b4a0)) = box29682_11_gram3_run64 := by decide +kernel

private def box29682_11_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_gram3_run64.bind (run row29682Orientation.signs 32 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a26350638672))).map Grid.toRows)
private def box29682_11_gram3_run96 : Option (Grid 12) := box29682_11_gram3_run96Rows.map Grid.ofRows
private theorem box29682_11_gram3_run96_eq : (box29682_11_gram3_run64.bind (run row29682Orientation.signs 32 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a26350638672)) = box29682_11_gram3_run96 := by decide +kernel

private def box29682_11_gram3_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_gram3_run96.bind (run row29682Orientation.signs 3 0x503153a995b7))).map Grid.toRows)
private def box29682_11_gram3_run128 : Option (Grid 12) := box29682_11_gram3_run128Rows.map Grid.ofRows
private theorem box29682_11_gram3_run128_eq : (box29682_11_gram3_run96.bind (run row29682Orientation.signs 3 0x503153a995b7)) = box29682_11_gram3_run128 := by decide +kernel

private theorem box29682_11_gram3_run : box29682_11_gram1_right.bind (run row29682Orientation.signs 131 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a2635063867287428361506175418160321085ba94b8429798a6549671866185a8637692a87286728742645181602130321085ba94b8429798a683a692a6a863a2637692b4a054a0a8608360b082a872987286728072874283612130321094b8429792a6a26398b28392809298722130321094b8b29892a6a263987297a0b4a094a064a0a470876021307620321042a792a68076b0a58563a263b092706276a09486a276a09390638392987276a087602130321064a790a6a0635063506176a0216061307620) = box29682_11_gram3_run128 :=
  run_from_eq row29682Orientation.signs 32 99 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a2635063867287428361506175418160321085ba94b8429798a6549671866185a8637692a87286728742645181602130321085ba94b8429798a683a692a6a863a2637692b4a054a0a8608360b082a872987286728072874283612130321094b8429792a6a26398b28392809298722130321094b8b29892a6a263987297a0b4a094a064a0a470876021307620321042a792a68076b0a58563a263b092706276a09486a276a09390638392987276a087602130321064a790a6a0635063506176a0216061307620 box29682_11_gram3_run0_eq (run_from_eq row29682Orientation.signs 32 67 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a2635063867287428361506175418160321085ba94b8429798a6549671866185a8637692a87286728742645181602130321085ba94b8429798a683a692a6a863a2637692b4a054a0a8608360b082a872987286728072874283612130321094b8429792a6a26398b28392809298722130321094b8b29892a6a263987297a0b4a094a064a0a470 box29682_11_gram3_run32_eq (run_from_eq row29682Orientation.signs 32 35 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a2635063867287428361506175418160321085ba94b8429798a6549671866185a8637692a87286728742645181602130321085ba94b8429798a683a692a6a863a2637692b4a0 box29682_11_gram3_run64_eq (run_from_eq row29682Orientation.signs 32 3 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a26350638672 box29682_11_gram3_run96_eq (box29682_11_gram3_run128_eq))))

def box29682_11_gram3 : Tree 12 := .close 131 0x503153a995b750b7b0a7b7847581b7a0b4a0a4708160b0a8718561857184a863a87286728742836140616451754175a085ba429783a67186b0a561857184a863a2635063867287428361506175418160321085ba94b8429798a6549671866185a8637692a87286728742645181602130321085ba94b8429798a683a692a6a863a2637692b4a054a0a8608360b082a872987286728072874283612130321094b8429792a6a26398b28392809298722130321094b8b29892a6a263987297a0b4a094a064a0a470876021307620321042a792a68076b0a58563a263b092706276a09486a276a09390638392987276a087602130321064a790a6a0635063506176a0216061307620
private theorem box29682_11_gram3_checked : box29682_11_gram3.checkToFrom row29682Orientation.signs (fun _ => false) box29682_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box29682_11_gram3_run (by decide +kernel)

def box29682_11_gram1 : Tree 12 := .split 1 0xa063 0 6 (68265267474020) box29682_11_gram2 box29682_11_gram3
private theorem box29682_11_gram1_checked : box29682_11_gram1.checkToFrom row29682Orientation.signs (fun _ => false) box29682_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box29682_11_gram1_run box29682_11_gram1_left_eq box29682_11_gram1_right_eq box29682_11_gram2_checked box29682_11_gram3_checked

private def box29682_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_gram0_right.bind (run row29682Orientation.signs 5 0xa190b0a5b06590635063))).map Grid.toRows)
private def box29682_11_gram4_run0 : Option (Grid 12) := box29682_11_gram4_run0Rows.map Grid.ofRows
private theorem box29682_11_gram4_run0_eq : (box29682_11_gram0_right.bind (run row29682Orientation.signs 5 0xa190b0a5b06590635063)) = box29682_11_gram4_run0 := by decide +kernel

private theorem box29682_11_gram4_run : box29682_11_gram0_right.bind (run row29682Orientation.signs 5 0xa190b0a5b06590635063) = box29682_11_gram4_run0 :=
  box29682_11_gram4_run0_eq

private def box29682_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_11_gram4_run0 0 0 0 6 (135502213577020) false).map Grid.toRows)
private def box29682_11_gram4_left : Option (Grid 12) := box29682_11_gram4_leftRows.map Grid.ofRows
private theorem box29682_11_gram4_left_eq : splitChild? row29682Orientation.signs box29682_11_gram4_run0 0 0 0 6 (135502213577020) false = box29682_11_gram4_left := by decide +kernel

private def box29682_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_11_gram4_run0 0 0 0 6 (135502213577020) true).map Grid.toRows)
private def box29682_11_gram4_right : Option (Grid 12) := box29682_11_gram4_rightRows.map Grid.ofRows
private theorem box29682_11_gram4_right_eq : splitChild? row29682Orientation.signs box29682_11_gram4_run0 0 0 0 6 (135502213577020) true = box29682_11_gram4_right := by decide +kernel

private theorem box29682_11_gram5_run : box29682_11_gram4_left.bind (run row29682Orientation.signs 0 0x0) = box29682_11_gram4_left :=
  run_from_zero row29682Orientation.signs 0 box29682_11_gram4_left

private def box29682_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_11_gram4_left 0 0 0 6 (120174493191496) false).map Grid.toRows)
private def box29682_11_gram5_left : Option (Grid 12) := box29682_11_gram5_leftRows.map Grid.ofRows
private theorem box29682_11_gram5_left_eq : splitChild? row29682Orientation.signs box29682_11_gram4_left 0 0 0 6 (120174493191496) false = box29682_11_gram5_left := by decide +kernel

private def box29682_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_11_gram4_left 0 0 0 6 (120174493191496) true).map Grid.toRows)
private def box29682_11_gram5_right : Option (Grid 12) := box29682_11_gram5_rightRows.map Grid.ofRows
private theorem box29682_11_gram5_right_eq : splitChild? row29682Orientation.signs box29682_11_gram4_left 0 0 0 6 (120174493191496) true = box29682_11_gram5_right := by decide +kernel

private def box29682_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_gram5_left.bind (run row29682Orientation.signs 18 0xa47091a37192a031a190947092a694a3a26343a1a291a031321091a3a163806221606130))).map Grid.toRows)
private def box29682_11_gram6_run0 : Option (Grid 12) := box29682_11_gram6_run0Rows.map Grid.ofRows
private theorem box29682_11_gram6_run0_eq : (box29682_11_gram5_left.bind (run row29682Orientation.signs 18 0xa47091a37192a031a190947092a694a3a26343a1a291a031321091a3a163806221606130)) = box29682_11_gram6_run0 := by decide +kernel

private theorem box29682_11_gram6_run : box29682_11_gram5_left.bind (run row29682Orientation.signs 18 0xa47091a37192a031a190947092a694a3a26343a1a291a031321091a3a163806221606130) = box29682_11_gram6_run0 :=
  box29682_11_gram6_run0_eq

private def box29682_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_11_gram6_run0 0 0 0 6 (112510632998734) false).map Grid.toRows)
private def box29682_11_gram6_left : Option (Grid 12) := box29682_11_gram6_leftRows.map Grid.ofRows
private theorem box29682_11_gram6_left_eq : splitChild? row29682Orientation.signs box29682_11_gram6_run0 0 0 0 6 (112510632998734) false = box29682_11_gram6_left := by decide +kernel

private def box29682_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_11_gram6_run0 0 0 0 6 (112510632998734) true).map Grid.toRows)
private def box29682_11_gram6_right : Option (Grid 12) := box29682_11_gram6_rightRows.map Grid.ofRows
private theorem box29682_11_gram6_right_eq : splitChild? row29682Orientation.signs box29682_11_gram6_run0 0 0 0 6 (112510632998734) true = box29682_11_gram6_right := by decide +kernel

private def box29682_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_gram6_left.bind (run row29682Orientation.signs 11 0x607470644061645176a064a054a0a470a06364916130))).map Grid.toRows)
private def box29682_11_gram7_run0 : Option (Grid 12) := box29682_11_gram7_run0Rows.map Grid.ofRows
private theorem box29682_11_gram7_run0_eq : (box29682_11_gram6_left.bind (run row29682Orientation.signs 11 0x607470644061645176a064a054a0a470a06364916130)) = box29682_11_gram7_run0 := by decide +kernel

private theorem box29682_11_gram7_run : box29682_11_gram6_left.bind (run row29682Orientation.signs 11 0x607470644061645176a064a054a0a470a06364916130) = box29682_11_gram7_run0 :=
  box29682_11_gram7_run0_eq

def box29682_11_gram7 : Tree 12 := .close 11 0x607470644061645176a064a054a0a470a06364916130
private theorem box29682_11_gram7_checked : box29682_11_gram7.checkToFrom row29682Orientation.signs (fun _ => false) box29682_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box29682_11_gram7_run (by decide +kernel)

private def box29682_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_gram6_right.bind (run row29682Orientation.signs 32 0x21b8b2a7b197b2a5b7848174a263526371928791b4a0b790326092a6b0a5b165b065817491a3a263a16390635063719287919861326190615061816021606130))).map Grid.toRows)
private def box29682_11_gram8_run0 : Option (Grid 12) := box29682_11_gram8_run0Rows.map Grid.ofRows
private theorem box29682_11_gram8_run0_eq : (box29682_11_gram6_right.bind (run row29682Orientation.signs 32 0x21b8b2a7b197b2a5b7848174a263526371928791b4a0b790326092a6b0a5b165b065817491a3a263a16390635063719287919861326190615061816021606130)) = box29682_11_gram8_run0 := by decide +kernel

private theorem box29682_11_gram8_run : box29682_11_gram6_right.bind (run row29682Orientation.signs 32 0x21b8b2a7b197b2a5b7848174a263526371928791b4a0b790326092a6b0a5b165b065817491a3a263a16390635063719287919861326190615061816021606130) = box29682_11_gram8_run0 :=
  box29682_11_gram8_run0_eq

def box29682_11_gram8 : Tree 12 := .close 32 0x21b8b2a7b197b2a5b7848174a263526371928791b4a0b790326092a6b0a5b165b065817491a3a263a16390635063719287919861326190615061816021606130
private theorem box29682_11_gram8_checked : box29682_11_gram8.checkToFrom row29682Orientation.signs (fun _ => false) box29682_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box29682_11_gram8_run (by decide +kernel)

def box29682_11_gram6 : Tree 12 := .split 18 0xa47091a37192a031a190947092a694a3a26343a1a291a031321091a3a163806221606130 0 6 (112510632998734) box29682_11_gram7 box29682_11_gram8
private theorem box29682_11_gram6_checked : box29682_11_gram6.checkToFrom row29682Orientation.signs (fun _ => false) box29682_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box29682_11_gram6_run box29682_11_gram6_left_eq box29682_11_gram6_right_eq box29682_11_gram7_checked box29682_11_gram8_checked

private def box29682_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_gram5_right.bind (run row29682Orientation.signs 27 0x92b8b297b78498728791b7a0b4a0a470b097b7848174a0318721b4a0b7907190a470b06591a3a163906350637062982176a021606130))).map Grid.toRows)
private def box29682_11_gram9_run0 : Option (Grid 12) := box29682_11_gram9_run0Rows.map Grid.ofRows
private theorem box29682_11_gram9_run0_eq : (box29682_11_gram5_right.bind (run row29682Orientation.signs 27 0x92b8b297b78498728791b7a0b4a0a470b097b7848174a0318721b4a0b7907190a470b06591a3a163906350637062982176a021606130)) = box29682_11_gram9_run0 := by decide +kernel

private theorem box29682_11_gram9_run : box29682_11_gram5_right.bind (run row29682Orientation.signs 27 0x92b8b297b78498728791b7a0b4a0a470b097b7848174a0318721b4a0b7907190a470b06591a3a163906350637062982176a021606130) = box29682_11_gram9_run0 :=
  box29682_11_gram9_run0_eq

def box29682_11_gram9 : Tree 12 := .close 27 0x92b8b297b78498728791b7a0b4a0a470b097b7848174a0318721b4a0b7907190a470b06591a3a163906350637062982176a021606130
private theorem box29682_11_gram9_checked : box29682_11_gram9.checkToFrom row29682Orientation.signs (fun _ => false) box29682_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box29682_11_gram9_run (by decide +kernel)

def box29682_11_gram5 : Tree 12 := .split 0 0x0 0 6 (120174493191496) box29682_11_gram6 box29682_11_gram9
private theorem box29682_11_gram5_checked : box29682_11_gram5.checkToFrom row29682Orientation.signs (fun _ => false) box29682_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box29682_11_gram5_run box29682_11_gram5_left_eq box29682_11_gram5_right_eq box29682_11_gram6_checked box29682_11_gram9_checked

private def box29682_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_11_gram4_right.bind (run row29682Orientation.signs 1 0x6130))).map Grid.toRows)
private def box29682_11_gram10_run0 : Option (Grid 12) := box29682_11_gram10_run0Rows.map Grid.ofRows
private theorem box29682_11_gram10_run0_eq : (box29682_11_gram4_right.bind (run row29682Orientation.signs 1 0x6130)) = box29682_11_gram10_run0 := by decide +kernel

private theorem box29682_11_gram10_run : box29682_11_gram4_right.bind (run row29682Orientation.signs 1 0x6130) = box29682_11_gram10_run0 :=
  box29682_11_gram10_run0_eq

def box29682_11_gram10 : Tree 12 := .close 1 0x6130
private theorem box29682_11_gram10_checked : box29682_11_gram10.checkToFrom row29682Orientation.signs (fun _ => false) box29682_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box29682_11_gram10_run (by decide +kernel)

def box29682_11_gram4 : Tree 12 := .split 5 0xa190b0a5b06590635063 0 6 (135502213577020) box29682_11_gram5 box29682_11_gram10
private theorem box29682_11_gram4_checked : box29682_11_gram4.checkToFrom row29682Orientation.signs (fun _ => false) box29682_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box29682_11_gram4_run box29682_11_gram4_left_eq box29682_11_gram4_right_eq box29682_11_gram5_checked box29682_11_gram10_checked

def box29682_11_gram0 : Tree 12 := .split 10 0xb6a5a596b69595632130b7a9329795a360a3a470 0 6 (104846772805973) box29682_11_gram1 box29682_11_gram4
private theorem box29682_11_gram0_checked : box29682_11_gram0.checkToFrom row29682Orientation.signs (fun _ => false) box29682_11_start = true :=
  Tree.checkToFrom_split_eq box29682_11_gram0_run box29682_11_gram0_left_eq box29682_11_gram0_right_eq box29682_11_gram1_checked box29682_11_gram4_checked

def box29682_11 : CoherenceTree 12 := .box box29682_11_gram0

theorem box29682_11_checked : box29682_11.withAngles row29682Pattern row29682Orientation.signs row29682Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29682Pattern) (s := row29682Orientation.signs) (cuts := row29682Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box29682_11_gram0)
    box29682_11_start_eq box29682_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
