module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 24044 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box24044_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row24044Pattern row24044Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box24044_0_start : Option (Grid 12) := box24044_0_startRows.map Grid.ofRows
private theorem box24044_0_start_eq : (some (angleStart row24044Pattern row24044Cuts (203787883138514, 205265626766245))) = box24044_0_start := by decide +kernel

private def box24044_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_0_start.bind (run row24044Orientation.signs 32 0x7385b35482534253753243213240213073854253753243213240213042534321324021304253324042534321213032404253b0514321324021304253432132402130ba84805143215021b64032402130321073854385a87584b18451b0416490214021303210))).map Grid.toRows)
private def box24044_0_gram0_run0 : Option (Grid 12) := box24044_0_gram0_run0Rows.map Grid.ofRows
private theorem box24044_0_gram0_run0_eq : (box24044_0_start.bind (run row24044Orientation.signs 32 0x7385b35482534253753243213240213073854253753243213240213042534321324021304253324042534321213032404253b0514321324021304253432132402130ba84805143215021b64032402130321073854385a87584b18451b0416490214021303210)) = box24044_0_gram0_run0 := by decide +kernel

private def box24044_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_0_gram0_run0.bind (run row24044Orientation.signs 19 0x7385b35482534253753243213240213073854253753243213240213042534321324021304253))).map Grid.toRows)
private def box24044_0_gram0_run32 : Option (Grid 12) := box24044_0_gram0_run32Rows.map Grid.ofRows
private theorem box24044_0_gram0_run32_eq : (box24044_0_gram0_run0.bind (run row24044Orientation.signs 19 0x7385b35482534253753243213240213073854253753243213240213042534321324021304253)) = box24044_0_gram0_run32 := by decide +kernel

private theorem box24044_0_gram0_run : box24044_0_start.bind (run row24044Orientation.signs 51 0x7385b35482534253753243213240213073854253753243213240213042534321324021304253324042534321213032404253b0514321324021304253432132402130ba84805143215021b64032402130321073854385a87584b18451b0416490214021303210) = box24044_0_gram0_run32 :=
  run_from_eq row24044Orientation.signs 32 19 0x7385b35482534253753243213240213073854253753243213240213042534321324021304253324042534321213032404253b0514321324021304253432132402130ba84805143215021b64032402130321073854385a87584b18451b0416490214021303210 box24044_0_gram0_run0_eq (box24044_0_gram0_run32_eq)

private def box24044_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_0_gram0_run32 0 0 3 11 (-136263514106637) false).map Grid.toRows)
private def box24044_0_gram0_left : Option (Grid 12) := box24044_0_gram0_leftRows.map Grid.ofRows
private theorem box24044_0_gram0_left_eq : splitChild? row24044Orientation.signs box24044_0_gram0_run32 0 0 3 11 (-136263514106637) false = box24044_0_gram0_left := by decide +kernel

private def box24044_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_0_gram0_run32 0 0 3 11 (-136263514106637) true).map Grid.toRows)
private def box24044_0_gram0_right : Option (Grid 12) := box24044_0_gram0_rightRows.map Grid.ofRows
private theorem box24044_0_gram0_right_eq : splitChild? row24044Orientation.signs box24044_0_gram0_run32 0 0 3 11 (-136263514106637) true = box24044_0_gram0_right := by decide +kernel

private def box24044_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_0_gram0_left.bind (run row24044Orientation.signs 32 0x65a7658775867685867576a486937532743265b1b6906490324063b865a864a761b576857385a875867576a461a498b3869342539043637276427532743265b14051b6906490324065a864a77385a185a87586a476a461a4b35486934253984390436372764275328432743250b161b0324063b943b864a77385a185a87576a498b3b0834253764275327432b031432132402130))).map Grid.toRows)
private def box24044_0_gram1_run0 : Option (Grid 12) := box24044_0_gram1_run0Rows.map Grid.ofRows
private theorem box24044_0_gram1_run0_eq : (box24044_0_gram0_left.bind (run row24044Orientation.signs 32 0x65a7658775867685867576a486937532743265b1b6906490324063b865a864a761b576857385a875867576a461a498b3869342539043637276427532743265b14051b6906490324065a864a77385a185a87586a476a461a4b35486934253984390436372764275328432743250b161b0324063b943b864a77385a185a87576a498b3b0834253764275327432b031432132402130)) = box24044_0_gram1_run0 := by decide +kernel

private def box24044_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_0_gram1_run0.bind (run row24044Orientation.signs 32 0x65a7658775867685867576a486937532743265b1b6906490324063b865a864a761b576857385a875867576a461a498b3869342539043637276427532743265b14051b6906490324065a864a77385a185a87586a4))).map Grid.toRows)
private def box24044_0_gram1_run32 : Option (Grid 12) := box24044_0_gram1_run32Rows.map Grid.ofRows
private theorem box24044_0_gram1_run32_eq : (box24044_0_gram1_run0.bind (run row24044Orientation.signs 32 0x65a7658775867685867576a486937532743265b1b6906490324063b865a864a761b576857385a875867576a461a498b3869342539043637276427532743265b14051b6906490324065a864a77385a185a87586a4)) = box24044_0_gram1_run32 := by decide +kernel

private def box24044_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_0_gram1_run32.bind (run row24044Orientation.signs 10 0x65a7658775867685867576a486937532743265b1))).map Grid.toRows)
private def box24044_0_gram1_run64 : Option (Grid 12) := box24044_0_gram1_run64Rows.map Grid.ofRows
private theorem box24044_0_gram1_run64_eq : (box24044_0_gram1_run32.bind (run row24044Orientation.signs 10 0x65a7658775867685867576a486937532743265b1)) = box24044_0_gram1_run64 := by decide +kernel

private theorem box24044_0_gram1_run : box24044_0_gram0_left.bind (run row24044Orientation.signs 74 0x65a7658775867685867576a486937532743265b1b6906490324063b865a864a761b576857385a875867576a461a498b3869342539043637276427532743265b14051b6906490324065a864a77385a185a87586a476a461a4b35486934253984390436372764275328432743250b161b0324063b943b864a77385a185a87576a498b3b0834253764275327432b031432132402130) = box24044_0_gram1_run64 :=
  run_from_eq row24044Orientation.signs 32 42 0x65a7658775867685867576a486937532743265b1b6906490324063b865a864a761b576857385a875867576a461a498b3869342539043637276427532743265b14051b6906490324065a864a77385a185a87586a476a461a4b35486934253984390436372764275328432743250b161b0324063b943b864a77385a185a87576a498b3b0834253764275327432b031432132402130 box24044_0_gram1_run0_eq (run_from_eq row24044Orientation.signs 32 10 0x65a7658775867685867576a486937532743265b1b6906490324063b865a864a761b576857385a875867576a461a498b3869342539043637276427532743265b14051b6906490324065a864a77385a185a87586a4 box24044_0_gram1_run32_eq (box24044_0_gram1_run64_eq))

def box24044_0_gram1 : Tree 12 := .close 74 0x65a7658775867685867576a486937532743265b1b6906490324063b865a864a761b576857385a875867576a461a498b3869342539043637276427532743265b14051b6906490324065a864a77385a185a87586a476a461a4b35486934253984390436372764275328432743250b161b0324063b943b864a77385a185a87576a498b3b0834253764275327432b031432132402130
private theorem box24044_0_gram1_checked : box24044_0_gram1.checkToFrom row24044Orientation.signs (fun _ => false) box24044_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box24044_0_gram1_run (by decide +kernel)

private def box24044_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_0_gram0_right.bind (run row24044Orientation.signs 32 0xba8686a5a875a8b4a5b4753265b1b6a1ba81b690ba60a1b865a886a77385a875a8b4a1b4a0b461a4ba849043a07276427532843274327032a8b186b1a241432161b0b6906490ba60324021409043a0727032a0b14051ba41a241b690a05450b1a296a185a87561a4b08392438642))).map Grid.toRows)
private def box24044_0_gram2_run0 : Option (Grid 12) := box24044_0_gram2_run0Rows.map Grid.ofRows
private theorem box24044_0_gram2_run0_eq : (box24044_0_gram0_right.bind (run row24044Orientation.signs 32 0xba8686a5a875a8b4a5b4753265b1b6a1ba81b690ba60a1b865a886a77385a875a8b4a1b4a0b461a4ba849043a07276427532843274327032a8b186b1a241432161b0b6906490ba60324021409043a0727032a0b14051ba41a241b690a05450b1a296a185a87561a4b08392438642)) = box24044_0_gram2_run0 := by decide +kernel

private def box24044_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_0_gram2_run0.bind (run row24044Orientation.signs 23 0xba8686a5a875a8b4a5b4753265b1b6a1ba81b690ba60a1b865a886a77385a875a8b4a1b4a0b461a4ba849043a072))).map Grid.toRows)
private def box24044_0_gram2_run32 : Option (Grid 12) := box24044_0_gram2_run32Rows.map Grid.ofRows
private theorem box24044_0_gram2_run32_eq : (box24044_0_gram2_run0.bind (run row24044Orientation.signs 23 0xba8686a5a875a8b4a5b4753265b1b6a1ba81b690ba60a1b865a886a77385a875a8b4a1b4a0b461a4ba849043a072)) = box24044_0_gram2_run32 := by decide +kernel

private theorem box24044_0_gram2_run : box24044_0_gram0_right.bind (run row24044Orientation.signs 55 0xba8686a5a875a8b4a5b4753265b1b6a1ba81b690ba60a1b865a886a77385a875a8b4a1b4a0b461a4ba849043a07276427532843274327032a8b186b1a241432161b0b6906490ba60324021409043a0727032a0b14051ba41a241b690a05450b1a296a185a87561a4b08392438642) = box24044_0_gram2_run32 :=
  run_from_eq row24044Orientation.signs 32 23 0xba8686a5a875a8b4a5b4753265b1b6a1ba81b690ba60a1b865a886a77385a875a8b4a1b4a0b461a4ba849043a07276427532843274327032a8b186b1a241432161b0b6906490ba60324021409043a0727032a0b14051ba41a241b690a05450b1a296a185a87561a4b08392438642 box24044_0_gram2_run0_eq (box24044_0_gram2_run32_eq)

def box24044_0_gram2 : Tree 12 := .close 55 0xba8686a5a875a8b4a5b4753265b1b6a1ba81b690ba60a1b865a886a77385a875a8b4a1b4a0b461a4ba849043a07276427532843274327032a8b186b1a241432161b0b6906490ba60324021409043a0727032a0b14051ba41a241b690a05450b1a296a185a87561a4b08392438642
private theorem box24044_0_gram2_checked : box24044_0_gram2.checkToFrom row24044Orientation.signs (fun _ => false) box24044_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box24044_0_gram2_run (by decide +kernel)

def box24044_0_gram0 : Tree 12 := .split 51 0x7385b35482534253753243213240213073854253753243213240213042534321324021304253324042534321213032404253b0514321324021304253432132402130ba84805143215021b64032402130321073854385a87584b18451b0416490214021303210 3 11 (-136263514106637) box24044_0_gram1 box24044_0_gram2
private theorem box24044_0_gram0_checked : box24044_0_gram0.checkToFrom row24044Orientation.signs (fun _ => false) box24044_0_start = true :=
  Tree.checkToFrom_split_eq box24044_0_gram0_run box24044_0_gram0_left_eq box24044_0_gram0_right_eq box24044_0_gram1_checked box24044_0_gram2_checked

def box24044_0 : CoherenceTree 12 := .box box24044_0_gram0

theorem box24044_0_checked : box24044_0.withAngles row24044Pattern row24044Orientation.signs row24044Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row24044Pattern) (s := row24044Orientation.signs) (cuts := row24044Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box24044_0_gram0)
    box24044_0_start_eq box24044_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
