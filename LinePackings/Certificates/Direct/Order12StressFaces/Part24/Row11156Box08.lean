module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box08.box11156_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box08.box11156_8_gram44

/-! # Gram checks for row 11156 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11156_8_gram0 : Tree 12 := .split 2 0xa0427261 3 6 (113835126252791) box11156_8_gram1 box11156_8_gram44
private theorem box11156_8_gram0_checked : box11156_8_gram0.checkToFrom row11156Orientation.signs (fun _ => false) box11156_8_start = true :=
  Tree.checkToFrom_split_eq box11156_8_gram0_run box11156_8_gram0_left_eq box11156_8_gram0_right_eq box11156_8_gram1_checked box11156_8_gram44_checked

def box11156_8 : CoherenceTree 12 := .box box11156_8_gram0

theorem box11156_8_checked : box11156_8.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11156Pattern) (s := row11156Orientation.signs) (cuts := row11156Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11156_8_gram0)
    box11156_8_start_eq box11156_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
