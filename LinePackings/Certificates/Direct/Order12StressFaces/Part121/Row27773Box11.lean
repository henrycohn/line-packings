module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.box27773_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.box27773_11_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.box27773_11_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.box27773_11_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.box27773_11_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.box27773_11_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.box27773_11_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.box27773_11_gram92

/-! # Gram checks for row 27773 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27773_11_gram6 : Tree 12 := .split 0 0x0 1 2 (57732647687771) box27773_11_gram7 box27773_11_gram16
private theorem box27773_11_gram6_checked : box27773_11_gram6.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram6_run box27773_11_gram6_left_eq box27773_11_gram6_right_eq box27773_11_gram7_checked box27773_11_gram16_checked

def box27773_11_gram2 : Tree 12 := .split 2 0xa2878271 0 5 (74273345197498) box27773_11_gram3 box27773_11_gram6
private theorem box27773_11_gram2_checked : box27773_11_gram2.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram2_run box27773_11_gram2_left_eq box27773_11_gram2_right_eq box27773_11_gram3_checked box27773_11_gram6_checked

def box27773_11_gram1 : Tree 12 := .split 0 0x0 1 2 (89969324970444) box27773_11_gram2 box27773_11_gram41
private theorem box27773_11_gram1_checked : box27773_11_gram1.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram1_run box27773_11_gram1_left_eq box27773_11_gram1_right_eq box27773_11_gram2_checked box27773_11_gram41_checked

def box27773_11_gram56 : Tree 12 := .split 1 0x4051 1 2 (57732647687771) box27773_11_gram57 box27773_11_gram70
private theorem box27773_11_gram56_checked : box27773_11_gram56.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram56_run box27773_11_gram56_left_eq box27773_11_gram56_right_eq box27773_11_gram57_checked box27773_11_gram70_checked

def box27773_11_gram55 : Tree 12 := .split 2 0xa2878271 0 5 (163571857746970) box27773_11_gram56 box27773_11_gram87
private theorem box27773_11_gram55_checked : box27773_11_gram55.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram55_run box27773_11_gram55_left_eq box27773_11_gram55_right_eq box27773_11_gram56_checked box27773_11_gram87_checked

def box27773_11_gram54 : Tree 12 := .split 0 0x0 1 2 (89969324970444) box27773_11_gram55 box27773_11_gram92
private theorem box27773_11_gram54_checked : box27773_11_gram54.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram54_run box27773_11_gram54_left_eq box27773_11_gram54_right_eq box27773_11_gram55_checked box27773_11_gram92_checked

def box27773_11_gram0 : Tree 12 := .split 7 0x21303210a6b4b764a78192402130 0 5 (118922601472234) box27773_11_gram1 box27773_11_gram54
private theorem box27773_11_gram0_checked : box27773_11_gram0.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_start = true :=
  Tree.checkToFrom_split_eq box27773_11_gram0_run box27773_11_gram0_left_eq box27773_11_gram0_right_eq box27773_11_gram1_checked box27773_11_gram54_checked

def box27773_11 : CoherenceTree 12 := .box box27773_11_gram0

theorem box27773_11_checked : box27773_11.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27773Pattern) (s := row27773Orientation.signs) (cuts := row27773Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27773_11_gram0)
    box27773_11_start_eq box27773_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
