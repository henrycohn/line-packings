module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box14.box12266_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box14.box12266_14_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box14.box12266_14_gram92

/-! # Gram checks for row 12266 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12266_14_gram1 : Tree 12 := .split 1 0x7431 4 6 (-119053892000608) box12266_14_gram2 box12266_14_gram75
private theorem box12266_14_gram1_checked : box12266_14_gram1.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram1_run box12266_14_gram1_left_eq box12266_14_gram1_right_eq box12266_14_gram2_checked box12266_14_gram75_checked

def box12266_14_gram0 : Tree 12 := .split 9 0x21303210213032102130321021306397a7b2 3 4 (119053892000608) box12266_14_gram1 box12266_14_gram92
private theorem box12266_14_gram0_checked : box12266_14_gram0.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_start = true :=
  Tree.checkToFrom_split_eq box12266_14_gram0_run box12266_14_gram0_left_eq box12266_14_gram0_right_eq box12266_14_gram1_checked box12266_14_gram92_checked

def box12266_14 : CoherenceTree 12 := .box box12266_14_gram0

theorem box12266_14_checked : box12266_14.withAngles row12266Pattern row12266Orientation.signs row12266Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12266Pattern) (s := row12266Orientation.signs) (cuts := row12266Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12266_14_gram0)
    box12266_14_start_eq box12266_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
