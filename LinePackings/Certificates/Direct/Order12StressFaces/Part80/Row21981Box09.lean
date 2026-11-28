module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box09.box21981_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box09.box21981_9_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box09.box21981_9_gram10

/-! # Gram checks for row 21981 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21981_9_gram2 : Tree 12 := .split 0 0x0 1 2 (87413832816476) box21981_9_gram3 box21981_9_gram10
private theorem box21981_9_gram2_checked : box21981_9_gram2.checkToFrom row21981Orientation.signs (fun _ => false) box21981_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21981_9_gram2_run box21981_9_gram2_left_eq box21981_9_gram2_right_eq box21981_9_gram3_checked box21981_9_gram10_checked

def box21981_9_gram0 : Tree 12 := .split 19 0x2130321021533210215321303210215321303210215321303210738571532153946021303210 0 7 (136304567530442) box21981_9_gram1 box21981_9_gram2
private theorem box21981_9_gram0_checked : box21981_9_gram0.checkToFrom row21981Orientation.signs (fun _ => false) box21981_9_start = true :=
  Tree.checkToFrom_split_eq box21981_9_gram0_run box21981_9_gram0_left_eq box21981_9_gram0_right_eq box21981_9_gram1_checked box21981_9_gram2_checked

def box21981_9 : CoherenceTree 12 := .box box21981_9_gram0

theorem box21981_9_checked : box21981_9.withAngles row21981Pattern row21981Orientation.signs row21981Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21981Pattern) (s := row21981Orientation.signs) (cuts := row21981Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21981_9_gram0)
    box21981_9_start_eq box21981_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
