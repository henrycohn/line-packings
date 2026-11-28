module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box04.box21932_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box04.box21932_4_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box04.box21932_4_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box04.box21932_4_gram44

/-! # Gram checks for row 21932 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21932_4_gram15 : Tree 12 := .split 0 0x0 1 2 (79668710669709) box21932_4_gram16 box21932_4_gram29
private theorem box21932_4_gram15_checked : box21932_4_gram15.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box21932_4_gram15_run box21932_4_gram15_left_eq box21932_4_gram15_right_eq box21932_4_gram16_checked box21932_4_gram29_checked

def box21932_4_gram14 : Tree 12 := .split 4 0x2153321021532130 2 4 (-61850341104026) box21932_4_gram15 box21932_4_gram44
private theorem box21932_4_gram14_checked : box21932_4_gram14.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21932_4_gram14_run box21932_4_gram14_left_eq box21932_4_gram14_right_eq box21932_4_gram15_checked box21932_4_gram44_checked

def box21932_4_gram0 : Tree 12 := .split 4 0xa064735185319460 2 4 (-105795742280142) box21932_4_gram1 box21932_4_gram14
private theorem box21932_4_gram0_checked : box21932_4_gram0.checkToFrom row21932Orientation.signs (fun _ => false) box21932_4_start = true :=
  Tree.checkToFrom_split_eq box21932_4_gram0_run box21932_4_gram0_left_eq box21932_4_gram0_right_eq box21932_4_gram1_checked box21932_4_gram14_checked

def box21932_4 : CoherenceTree 12 := .box box21932_4_gram0

theorem box21932_4_checked : box21932_4.withAngles row21932Pattern row21932Orientation.signs row21932Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21932Pattern) (s := row21932Orientation.signs) (cuts := row21932Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box21932_4_gram0)
    box21932_4_start_eq box21932_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
