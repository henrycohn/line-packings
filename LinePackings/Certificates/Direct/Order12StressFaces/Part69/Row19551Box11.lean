module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19551 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19551_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19551Pattern row19551Cuts (208221114021707, 208959985835573)))).map Grid.toRows)
private def box19551_11_start : Option (Grid 12) := box19551_11_startRows.map Grid.ofRows
private theorem box19551_11_start_eq : (some (angleStart row19551Pattern row19551Cuts (208221114021707, 208959985835573))) = box19551_11_start := by decide +kernel

private def box19551_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19551_11_start.bind (run row19551Orientation.signs 32 0x53626532536132106375615321535362536163512180321082b5816585638263215353626532b271726121303210637572532153b78121303210b78581658563215365718561536121303210637561757165215365717561536182302130321063756175217571656571756153617261635121303210))).map Grid.toRows)
private def box19551_11_gram0_run0 : Option (Grid 12) := box19551_11_gram0_run0Rows.map Grid.ofRows
private theorem box19551_11_gram0_run0_eq : (box19551_11_start.bind (run row19551Orientation.signs 32 0x53626532536132106375615321535362536163512180321082b5816585638263215353626532b271726121303210637572532153b78121303210b78581658563215365718561536121303210637561757165215365717561536182302130321063756175217571656571756153617261635121303210)) = box19551_11_gram0_run0 := by decide +kernel

private def box19551_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19551_11_gram0_run0.bind (run row19551Orientation.signs 27 0x53626532536132106375615321535362536163512180321082b5816585638263215353626532b271726121303210637572532153b781))).map Grid.toRows)
private def box19551_11_gram0_run32 : Option (Grid 12) := box19551_11_gram0_run32Rows.map Grid.ofRows
private theorem box19551_11_gram0_run32_eq : (box19551_11_gram0_run0.bind (run row19551Orientation.signs 27 0x53626532536132106375615321535362536163512180321082b5816585638263215353626532b271726121303210637572532153b781)) = box19551_11_gram0_run32 := by decide +kernel

private theorem box19551_11_gram0_run : box19551_11_start.bind (run row19551Orientation.signs 59 0x53626532536132106375615321535362536163512180321082b5816585638263215353626532b271726121303210637572532153b78121303210b78581658563215365718561536121303210637561757165215365717561536182302130321063756175217571656571756153617261635121303210) = box19551_11_gram0_run32 :=
  run_from_eq row19551Orientation.signs 32 27 0x53626532536132106375615321535362536163512180321082b5816585638263215353626532b271726121303210637572532153b78121303210b78581658563215365718561536121303210637561757165215365717561536182302130321063756175217571656571756153617261635121303210 box19551_11_gram0_run0_eq (box19551_11_gram0_run32_eq)

def box19551_11_gram0 : Tree 12 := .close 59 0x53626532536132106375615321535362536163512180321082b5816585638263215353626532b271726121303210637572532153b78121303210b78581658563215365718561536121303210637561757165215365717561536182302130321063756175217571656571756153617261635121303210
private theorem box19551_11_gram0_checked : box19551_11_gram0.checkToFrom row19551Orientation.signs (fun _ => false) box19551_11_start = true :=
  Tree.checkToFrom_close_eq box19551_11_gram0_run (by decide +kernel)

def box19551_11 : CoherenceTree 12 := .box box19551_11_gram0

theorem box19551_11_checked : box19551_11.withAngles row19551Pattern row19551Orientation.signs row19551Cuts
    (fun _ _ => false) (208221114021707, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19551Pattern) (s := row19551Orientation.signs) (cuts := row19551Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208959985835573)) (t := box19551_11_gram0)
    box19551_11_start_eq box19551_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
