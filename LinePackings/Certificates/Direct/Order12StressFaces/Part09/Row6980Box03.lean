module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box03.box6980_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box03.box6980_3_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box03.box6980_3_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box03.box6980_3_gram36

/-! # Gram checks for row 6980 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box6980_3_gram7 : Tree 12 := .split 0 0x0 3 5 (-82236993450192) box6980_3_gram8 box6980_3_gram23
private theorem box6980_3_gram7_checked : box6980_3_gram7.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box6980_3_gram7_run box6980_3_gram7_left_eq box6980_3_gram7_right_eq box6980_3_gram8_checked box6980_3_gram23_checked

def box6980_3_gram6 : Tree 12 := .split 1 0x7261 3 4 (111046945961443) box6980_3_gram7 box6980_3_gram36
private theorem box6980_3_gram6_checked : box6980_3_gram6.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box6980_3_gram6_run box6980_3_gram6_left_eq box6980_3_gram6_right_eq box6980_3_gram7_checked box6980_3_gram36_checked

def box6980_3_gram0 : Tree 12 := .split 9 0x826121303210213032103261217095867261 1 5 (-40138987744324) box6980_3_gram1 box6980_3_gram6
private theorem box6980_3_gram0_checked : box6980_3_gram0.checkToFrom row6980Orientation.signs (fun _ => false) box6980_3_start = true :=
  Tree.checkToFrom_split_eq box6980_3_gram0_run box6980_3_gram0_left_eq box6980_3_gram0_right_eq box6980_3_gram1_checked box6980_3_gram6_checked

def box6980_3 : CoherenceTree 12 := .box box6980_3_gram0

theorem box6980_3_checked : box6980_3.withAngles row6980Pattern row6980Orientation.signs row6980Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6980Pattern) (s := row6980Orientation.signs) (cuts := row6980Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box6980_3_gram0)
    box6980_3_start_eq box6980_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
