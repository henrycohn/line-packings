module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box09.box27654_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box09.box27654_9_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box09.box27654_9_gram60

/-! # Gram checks for row 27654 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27654_9_gram1 : Tree 12 := .split 1 0x8072 1 7 (-99105104960547) box27654_9_gram2 box27654_9_gram23
private theorem box27654_9_gram1_checked : box27654_9_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram1_run box27654_9_gram1_left_eq box27654_9_gram1_right_eq box27654_9_gram2_checked box27654_9_gram23_checked

def box27654_9_gram0 : Tree 12 := .split 5 0xa152a052853121509140 0 7 (116428127277675) box27654_9_gram1 box27654_9_gram60
private theorem box27654_9_gram0_checked : box27654_9_gram0.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_start = true :=
  Tree.checkToFrom_split_eq box27654_9_gram0_run box27654_9_gram0_left_eq box27654_9_gram0_right_eq box27654_9_gram1_checked box27654_9_gram60_checked

def box27654_9 : CoherenceTree 12 := .box box27654_9_gram0

theorem box27654_9_checked : box27654_9.withAngles row27654Pattern row27654Orientation.signs row27654Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27654Pattern) (s := row27654Orientation.signs) (cuts := row27654Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27654_9_gram0)
    box27654_9_start_eq box27654_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
