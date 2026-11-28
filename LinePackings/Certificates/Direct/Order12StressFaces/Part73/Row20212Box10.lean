module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20212 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20212_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20212Pattern row20212Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box20212_10_start : Option (Grid 12) := box20212_10_startRows.map Grid.ofRows
private theorem box20212_10_start_eq : (some (angleStart row20212Pattern row20212Cuts (207851678114774, 208221114021707))) = box20212_10_start := by decide +kernel

private def box20212_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_start.bind (run row20212Orientation.signs 32 0x9253425392436592605240519341432150213240214021304051432150213240214021304253405143215021324021402130425340514321502132402130425343213240213032104321213032109385ba71214021303210))).map Grid.toRows)
private def box20212_10_gram0_run0 : Option (Grid 12) := box20212_10_gram0_run0Rows.map Grid.ofRows
private theorem box20212_10_gram0_run0_eq : (box20212_10_start.bind (run row20212Orientation.signs 32 0x9253425392436592605240519341432150213240214021304051432150213240214021304253405143215021324021402130425340514321502132402130425343213240213032104321213032109385ba71214021303210)) = box20212_10_gram0_run0 := by decide +kernel

private def box20212_10_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_gram0_run0.bind (run row20212Orientation.signs 12 0x925342539243659260524051934143215021324021402130))).map Grid.toRows)
private def box20212_10_gram0_run32 : Option (Grid 12) := box20212_10_gram0_run32Rows.map Grid.ofRows
private theorem box20212_10_gram0_run32_eq : (box20212_10_gram0_run0.bind (run row20212Orientation.signs 12 0x925342539243659260524051934143215021324021402130)) = box20212_10_gram0_run32 := by decide +kernel

private theorem box20212_10_gram0_run : box20212_10_start.bind (run row20212Orientation.signs 44 0x9253425392436592605240519341432150213240214021304051432150213240214021304253405143215021324021402130425340514321502132402130425343213240213032104321213032109385ba71214021303210) = box20212_10_gram0_run32 :=
  run_from_eq row20212Orientation.signs 32 12 0x9253425392436592605240519341432150213240214021304051432150213240214021304253405143215021324021402130425340514321502132402130425343213240213032104321213032109385ba71214021303210 box20212_10_gram0_run0_eq (box20212_10_gram0_run32_eq)

private def box20212_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_10_gram0_run32 0 0 5 6 (83186063267049) false).map Grid.toRows)
private def box20212_10_gram0_left : Option (Grid 12) := box20212_10_gram0_leftRows.map Grid.ofRows
private theorem box20212_10_gram0_left_eq : splitChild? row20212Orientation.signs box20212_10_gram0_run32 0 0 5 6 (83186063267049) false = box20212_10_gram0_left := by decide +kernel

private def box20212_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_10_gram0_run32 0 0 5 6 (83186063267049) true).map Grid.toRows)
private def box20212_10_gram0_right : Option (Grid 12) := box20212_10_gram0_rightRows.map Grid.ofRows
private theorem box20212_10_gram0_right_eq : splitChild? row20212Orientation.signs box20212_10_gram0_run32 0 0 5 6 (83186063267049) true = box20212_10_gram0_right := by decide +kernel

private def box20212_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_gram0_left.bind (run row20212Orientation.signs 7 0x3240214042534051432150212130))).map Grid.toRows)
private def box20212_10_gram1_run0 : Option (Grid 12) := box20212_10_gram1_run0Rows.map Grid.ofRows
private theorem box20212_10_gram1_run0_eq : (box20212_10_gram0_left.bind (run row20212Orientation.signs 7 0x3240214042534051432150212130)) = box20212_10_gram1_run0 := by decide +kernel

private theorem box20212_10_gram1_run : box20212_10_gram0_left.bind (run row20212Orientation.signs 7 0x3240214042534051432150212130) = box20212_10_gram1_run0 :=
  box20212_10_gram1_run0_eq

private def box20212_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_10_gram1_run0 0 0 5 6 (54341016836073) false).map Grid.toRows)
private def box20212_10_gram1_left : Option (Grid 12) := box20212_10_gram1_leftRows.map Grid.ofRows
private theorem box20212_10_gram1_left_eq : splitChild? row20212Orientation.signs box20212_10_gram1_run0 0 0 5 6 (54341016836073) false = box20212_10_gram1_left := by decide +kernel

private def box20212_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_10_gram1_run0 0 0 5 6 (54341016836073) true).map Grid.toRows)
private def box20212_10_gram1_right : Option (Grid 12) := box20212_10_gram1_rightRows.map Grid.ofRows
private theorem box20212_10_gram1_right_eq : splitChild? row20212Orientation.signs box20212_10_gram1_run0 0 0 5 6 (54341016836073) true = box20212_10_gram1_right := by decide +kernel

private def box20212_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_gram1_left.bind (run row20212Orientation.signs 3 0x914393429265))).map Grid.toRows)
private def box20212_10_gram2_run0 : Option (Grid 12) := box20212_10_gram2_run0Rows.map Grid.ofRows
private theorem box20212_10_gram2_run0_eq : (box20212_10_gram1_left.bind (run row20212Orientation.signs 3 0x914393429265)) = box20212_10_gram2_run0 := by decide +kernel

private theorem box20212_10_gram2_run : box20212_10_gram1_left.bind (run row20212Orientation.signs 3 0x914393429265) = box20212_10_gram2_run0 :=
  box20212_10_gram2_run0_eq

private def box20212_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_10_gram2_run0 0 0 1 2 (81178754024847) false).map Grid.toRows)
private def box20212_10_gram2_left : Option (Grid 12) := box20212_10_gram2_leftRows.map Grid.ofRows
private theorem box20212_10_gram2_left_eq : splitChild? row20212Orientation.signs box20212_10_gram2_run0 0 0 1 2 (81178754024847) false = box20212_10_gram2_left := by decide +kernel

private def box20212_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_10_gram2_run0 0 0 1 2 (81178754024847) true).map Grid.toRows)
private def box20212_10_gram2_right : Option (Grid 12) := box20212_10_gram2_rightRows.map Grid.ofRows
private theorem box20212_10_gram2_right_eq : splitChild? row20212Orientation.signs box20212_10_gram2_run0 0 0 1 2 (81178754024847) true = box20212_10_gram2_right := by decide +kernel

private def box20212_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_gram2_left.bind (run row20212Orientation.signs 32 0x409690656094905495439562605293429042643240519241532143215021324021406320639886959354425385439052605293429132405193419241532143215021))).map Grid.toRows)
private def box20212_10_gram3_run0 : Option (Grid 12) := box20212_10_gram3_run0Rows.map Grid.ofRows
private theorem box20212_10_gram3_run0_eq : (box20212_10_gram2_left.bind (run row20212Orientation.signs 32 0x409690656094905495439562605293429042643240519241532143215021324021406320639886959354425385439052605293429132405193419241532143215021)) = box20212_10_gram3_run0 := by decide +kernel

private def box20212_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_gram3_run0.bind (run row20212Orientation.signs 1 0x4096))).map Grid.toRows)
private def box20212_10_gram3_run32 : Option (Grid 12) := box20212_10_gram3_run32Rows.map Grid.ofRows
private theorem box20212_10_gram3_run32_eq : (box20212_10_gram3_run0.bind (run row20212Orientation.signs 1 0x4096)) = box20212_10_gram3_run32 := by decide +kernel

private theorem box20212_10_gram3_run : box20212_10_gram2_left.bind (run row20212Orientation.signs 33 0x409690656094905495439562605293429042643240519241532143215021324021406320639886959354425385439052605293429132405193419241532143215021) = box20212_10_gram3_run32 :=
  run_from_eq row20212Orientation.signs 32 1 0x409690656094905495439562605293429042643240519241532143215021324021406320639886959354425385439052605293429132405193419241532143215021 box20212_10_gram3_run0_eq (box20212_10_gram3_run32_eq)

def box20212_10_gram3 : Tree 12 := .close 33 0x409690656094905495439562605293429042643240519241532143215021324021406320639886959354425385439052605293429132405193419241532143215021
private theorem box20212_10_gram3_checked : box20212_10_gram3.checkToFrom row20212Orientation.signs (fun _ => false) box20212_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box20212_10_gram3_run (by decide +kernel)

private def box20212_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_gram2_right.bind (run row20212Orientation.signs 13 0x9143934232404253405193419241532143215021213032404321))).map Grid.toRows)
private def box20212_10_gram4_run0 : Option (Grid 12) := box20212_10_gram4_run0Rows.map Grid.ofRows
private theorem box20212_10_gram4_run0_eq : (box20212_10_gram2_right.bind (run row20212Orientation.signs 13 0x9143934232404253405193419241532143215021213032404321)) = box20212_10_gram4_run0 := by decide +kernel

private theorem box20212_10_gram4_run : box20212_10_gram2_right.bind (run row20212Orientation.signs 13 0x9143934232404253405193419241532143215021213032404321) = box20212_10_gram4_run0 :=
  box20212_10_gram4_run0_eq

private def box20212_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_10_gram4_run0 0 0 5 6 (39918493620585) false).map Grid.toRows)
private def box20212_10_gram4_left : Option (Grid 12) := box20212_10_gram4_leftRows.map Grid.ofRows
private theorem box20212_10_gram4_left_eq : splitChild? row20212Orientation.signs box20212_10_gram4_run0 0 0 5 6 (39918493620585) false = box20212_10_gram4_left := by decide +kernel

private def box20212_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_10_gram4_run0 0 0 5 6 (39918493620585) true).map Grid.toRows)
private def box20212_10_gram4_right : Option (Grid 12) := box20212_10_gram4_rightRows.map Grid.ofRows
private theorem box20212_10_gram4_right_eq : splitChild? row20212Orientation.signs box20212_10_gram4_run0 0 0 5 6 (39918493620585) true = box20212_10_gram4_right := by decide +kernel

private def box20212_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_gram4_left.bind (run row20212Orientation.signs 26 0x80438490b2659062b6a160516194904264329241632191a6639592656194b6526452635261526052a942b2519341924143212130))).map Grid.toRows)
private def box20212_10_gram5_run0 : Option (Grid 12) := box20212_10_gram5_run0Rows.map Grid.ofRows
private theorem box20212_10_gram5_run0_eq : (box20212_10_gram4_left.bind (run row20212Orientation.signs 26 0x80438490b2659062b6a160516194904264329241632191a6639592656194b6526452635261526052a942b2519341924143212130)) = box20212_10_gram5_run0 := by decide +kernel

private theorem box20212_10_gram5_run : box20212_10_gram4_left.bind (run row20212Orientation.signs 26 0x80438490b2659062b6a160516194904264329241632191a6639592656194b6526452635261526052a942b2519341924143212130) = box20212_10_gram5_run0 :=
  box20212_10_gram5_run0_eq

private def box20212_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_10_gram5_run0 0 0 1 2 (93379065512271) false).map Grid.toRows)
private def box20212_10_gram5_left : Option (Grid 12) := box20212_10_gram5_leftRows.map Grid.ofRows
private theorem box20212_10_gram5_left_eq : splitChild? row20212Orientation.signs box20212_10_gram5_run0 0 0 1 2 (93379065512271) false = box20212_10_gram5_left := by decide +kernel

private def box20212_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_10_gram5_run0 0 0 1 2 (93379065512271) true).map Grid.toRows)
private def box20212_10_gram5_right : Option (Grid 12) := box20212_10_gram5_rightRows.map Grid.ofRows
private theorem box20212_10_gram5_right_eq : splitChild? row20212Orientation.signs box20212_10_gram5_run0 0 0 1 2 (93379065512271) true = box20212_10_gram5_right := by decide +kernel

private def box20212_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_gram5_left.bind (run row20212Orientation.signs 15 0x619491549562615265326432924163216194615264324251632143213210))).map Grid.toRows)
private def box20212_10_gram6_run0 : Option (Grid 12) := box20212_10_gram6_run0Rows.map Grid.ofRows
private theorem box20212_10_gram6_run0_eq : (box20212_10_gram5_left.bind (run row20212Orientation.signs 15 0x619491549562615265326432924163216194615264324251632143213210)) = box20212_10_gram6_run0 := by decide +kernel

private theorem box20212_10_gram6_run : box20212_10_gram5_left.bind (run row20212Orientation.signs 15 0x619491549562615265326432924163216194615264324251632143213210) = box20212_10_gram6_run0 :=
  box20212_10_gram6_run0_eq

def box20212_10_gram6 : Tree 12 := .close 15 0x619491549562615265326432924163216194615264324251632143213210
private theorem box20212_10_gram6_checked : box20212_10_gram6.checkToFrom row20212Orientation.signs (fun _ => false) box20212_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box20212_10_gram6_run (by decide +kernel)

private def box20212_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_gram5_right.bind (run row20212Orientation.signs 32 0xa17676b5b695a1946194a9649164756371636152a94265326432b6a176a17561a2619241632153214321b98032402130321063959365b0656194609493549054804390626152b0526052643242514051924163215321432160215021849021303210))).map Grid.toRows)
private def box20212_10_gram7_run0 : Option (Grid 12) := box20212_10_gram7_run0Rows.map Grid.ofRows
private theorem box20212_10_gram7_run0_eq : (box20212_10_gram5_right.bind (run row20212Orientation.signs 32 0xa17676b5b695a1946194a9649164756371636152a94265326432b6a176a17561a2619241632153214321b98032402130321063959365b0656194609493549054804390626152b0526052643242514051924163215321432160215021849021303210)) = box20212_10_gram7_run0 := by decide +kernel

private def box20212_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_gram7_run0.bind (run row20212Orientation.signs 17 0xa17676b5b695a1946194a9649164756371636152a94265326432b6a176a17561a261))).map Grid.toRows)
private def box20212_10_gram7_run32 : Option (Grid 12) := box20212_10_gram7_run32Rows.map Grid.ofRows
private theorem box20212_10_gram7_run32_eq : (box20212_10_gram7_run0.bind (run row20212Orientation.signs 17 0xa17676b5b695a1946194a9649164756371636152a94265326432b6a176a17561a261)) = box20212_10_gram7_run32 := by decide +kernel

private theorem box20212_10_gram7_run : box20212_10_gram5_right.bind (run row20212Orientation.signs 49 0xa17676b5b695a1946194a9649164756371636152a94265326432b6a176a17561a2619241632153214321b98032402130321063959365b0656194609493549054804390626152b0526052643242514051924163215321432160215021849021303210) = box20212_10_gram7_run32 :=
  run_from_eq row20212Orientation.signs 32 17 0xa17676b5b695a1946194a9649164756371636152a94265326432b6a176a17561a2619241632153214321b98032402130321063959365b0656194609493549054804390626152b0526052643242514051924163215321432160215021849021303210 box20212_10_gram7_run0_eq (box20212_10_gram7_run32_eq)

def box20212_10_gram7 : Tree 12 := .close 49 0xa17676b5b695a1946194a9649164756371636152a94265326432b6a176a17561a2619241632153214321b98032402130321063959365b0656194609493549054804390626152b0526052643242514051924163215321432160215021849021303210
private theorem box20212_10_gram7_checked : box20212_10_gram7.checkToFrom row20212Orientation.signs (fun _ => false) box20212_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box20212_10_gram7_run (by decide +kernel)

def box20212_10_gram5 : Tree 12 := .split 26 0x80438490b2659062b6a160516194904264329241632191a6639592656194b6526452635261526052a942b2519341924143212130 1 2 (93379065512271) box20212_10_gram6 box20212_10_gram7
private theorem box20212_10_gram5_checked : box20212_10_gram5.checkToFrom row20212Orientation.signs (fun _ => false) box20212_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box20212_10_gram5_run box20212_10_gram5_left_eq box20212_10_gram5_right_eq box20212_10_gram6_checked box20212_10_gram7_checked

private def box20212_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_gram4_right.bind (run row20212Orientation.signs 9 0x619491549143956264526152924143212130))).map Grid.toRows)
private def box20212_10_gram8_run0 : Option (Grid 12) := box20212_10_gram8_run0Rows.map Grid.ofRows
private theorem box20212_10_gram8_run0_eq : (box20212_10_gram4_right.bind (run row20212Orientation.signs 9 0x619491549143956264526152924143212130)) = box20212_10_gram8_run0 := by decide +kernel

private theorem box20212_10_gram8_run : box20212_10_gram4_right.bind (run row20212Orientation.signs 9 0x619491549143956264526152924143212130) = box20212_10_gram8_run0 :=
  box20212_10_gram8_run0_eq

def box20212_10_gram8 : Tree 12 := .close 9 0x619491549143956264526152924143212130
private theorem box20212_10_gram8_checked : box20212_10_gram8.checkToFrom row20212Orientation.signs (fun _ => false) box20212_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box20212_10_gram8_run (by decide +kernel)

def box20212_10_gram4 : Tree 12 := .split 13 0x9143934232404253405193419241532143215021213032404321 5 6 (39918493620585) box20212_10_gram5 box20212_10_gram8
private theorem box20212_10_gram4_checked : box20212_10_gram4.checkToFrom row20212Orientation.signs (fun _ => false) box20212_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box20212_10_gram4_run box20212_10_gram4_left_eq box20212_10_gram4_right_eq box20212_10_gram5_checked box20212_10_gram8_checked

def box20212_10_gram2 : Tree 12 := .split 3 0x914393429265 1 2 (81178754024847) box20212_10_gram3 box20212_10_gram4
private theorem box20212_10_gram2_checked : box20212_10_gram2.checkToFrom row20212Orientation.signs (fun _ => false) box20212_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box20212_10_gram2_run box20212_10_gram2_left_eq box20212_10_gram2_right_eq box20212_10_gram3_checked box20212_10_gram4_checked

private def box20212_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_gram1_right.bind (run row20212Orientation.signs 5 0x95629241914393429265))).map Grid.toRows)
private def box20212_10_gram9_run0 : Option (Grid 12) := box20212_10_gram9_run0Rows.map Grid.ofRows
private theorem box20212_10_gram9_run0_eq : (box20212_10_gram1_right.bind (run row20212Orientation.signs 5 0x95629241914393429265)) = box20212_10_gram9_run0 := by decide +kernel

private theorem box20212_10_gram9_run : box20212_10_gram1_right.bind (run row20212Orientation.signs 5 0x95629241914393429265) = box20212_10_gram9_run0 :=
  box20212_10_gram9_run0_eq

def box20212_10_gram9 : Tree 12 := .close 5 0x95629241914393429265
private theorem box20212_10_gram9_checked : box20212_10_gram9.checkToFrom row20212Orientation.signs (fun _ => false) box20212_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box20212_10_gram9_run (by decide +kernel)

def box20212_10_gram1 : Tree 12 := .split 7 0x3240214042534051432150212130 5 6 (54341016836073) box20212_10_gram2 box20212_10_gram9
private theorem box20212_10_gram1_checked : box20212_10_gram1.checkToFrom row20212Orientation.signs (fun _ => false) box20212_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box20212_10_gram1_run box20212_10_gram1_left_eq box20212_10_gram1_right_eq box20212_10_gram2_checked box20212_10_gram9_checked

private def box20212_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_10_gram0_right.bind (run row20212Orientation.signs 14 0x6194915464a361736453914395629362635243213240214021306320))).map Grid.toRows)
private def box20212_10_gram10_run0 : Option (Grid 12) := box20212_10_gram10_run0Rows.map Grid.ofRows
private theorem box20212_10_gram10_run0_eq : (box20212_10_gram0_right.bind (run row20212Orientation.signs 14 0x6194915464a361736453914395629362635243213240214021306320)) = box20212_10_gram10_run0 := by decide +kernel

private theorem box20212_10_gram10_run : box20212_10_gram0_right.bind (run row20212Orientation.signs 14 0x6194915464a361736453914395629362635243213240214021306320) = box20212_10_gram10_run0 :=
  box20212_10_gram10_run0_eq

def box20212_10_gram10 : Tree 12 := .close 14 0x6194915464a361736453914395629362635243213240214021306320
private theorem box20212_10_gram10_checked : box20212_10_gram10.checkToFrom row20212Orientation.signs (fun _ => false) box20212_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box20212_10_gram10_run (by decide +kernel)

def box20212_10_gram0 : Tree 12 := .split 44 0x9253425392436592605240519341432150213240214021304051432150213240214021304253405143215021324021402130425340514321502132402130425343213240213032104321213032109385ba71214021303210 5 6 (83186063267049) box20212_10_gram1 box20212_10_gram10
private theorem box20212_10_gram0_checked : box20212_10_gram0.checkToFrom row20212Orientation.signs (fun _ => false) box20212_10_start = true :=
  Tree.checkToFrom_split_eq box20212_10_gram0_run box20212_10_gram0_left_eq box20212_10_gram0_right_eq box20212_10_gram1_checked box20212_10_gram10_checked

def box20212_10 : CoherenceTree 12 := .box box20212_10_gram0

theorem box20212_10_checked : box20212_10.withAngles row20212Pattern row20212Orientation.signs row20212Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20212Pattern) (s := row20212Orientation.signs) (cuts := row20212Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box20212_10_gram0)
    box20212_10_start_eq box20212_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
