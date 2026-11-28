module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box09.box27704_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box09.box27704_9_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box09.box27704_9_gram42

/-! # Gram checks for row 27704 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27704_9_gram1 : Tree 12 := .split 0 0x0 2 3 (88332934911542) box27704_9_gram2 box27704_9_gram31
private theorem box27704_9_gram1_checked : box27704_9_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_9_gram1_run box27704_9_gram1_left_eq box27704_9_gram1_right_eq box27704_9_gram2_checked box27704_9_gram31_checked

def box27704_9_gram0 : Tree 12 := .split 6 0x321086b365b3b96321303210 0 8 (117528569079968) box27704_9_gram1 box27704_9_gram42
private theorem box27704_9_gram0_checked : box27704_9_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_9_start = true :=
  Tree.checkToFrom_split_eq box27704_9_gram0_run box27704_9_gram0_left_eq box27704_9_gram0_right_eq box27704_9_gram1_checked box27704_9_gram42_checked

def box27704_9 : CoherenceTree 12 := .box box27704_9_gram0

theorem box27704_9_checked : box27704_9.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27704_9_gram0)
    box27704_9_start_eq box27704_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
