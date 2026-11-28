module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box04.box20987_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box04.box20987_4_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box04.box20987_4_gram34

/-! # Gram checks for row 20987 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box20987_4_gram14 : Tree 12 := .split 17 0x70545410502121303210215321303210215370322130321021532130321021303210 0 11 (133162209843242) box20987_4_gram15 box20987_4_gram34
private theorem box20987_4_gram14_checked : box20987_4_gram14.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram14_run box20987_4_gram14_left_eq box20987_4_gram14_right_eq box20987_4_gram15_checked box20987_4_gram34_checked

def box20987_4_gram0 : Tree 12 := .split 8 0x21535471853132606340213063103210 0 11 (60689357013308) box20987_4_gram1 box20987_4_gram14
private theorem box20987_4_gram0_checked : box20987_4_gram0.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_start = true :=
  Tree.checkToFrom_split_eq box20987_4_gram0_run box20987_4_gram0_left_eq box20987_4_gram0_right_eq box20987_4_gram1_checked box20987_4_gram14_checked

def box20987_4 : CoherenceTree 12 := .box box20987_4_gram0

theorem box20987_4_checked : box20987_4.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20987Pattern) (s := row20987Orientation.signs) (cuts := row20987Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box20987_4_gram0)
    box20987_4_start_eq box20987_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
