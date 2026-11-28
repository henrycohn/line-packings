module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.box12133_11_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.box12133_11_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.box12133_11_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.box12133_11_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.box12133_11_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.box12133_11_gram132
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.box12133_11_gram146
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.box12133_11_gram155
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.box12133_11_gram185
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.box12133_11_gram226
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.box12133_11_gram245
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.box12133_11_gram247
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.box12133_11_gram290

/-! # Gram checks for row 12133 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_11_gram29 : Tree 12 := .split 0 0x0 1 8 (74273345197498) box12133_11_gram30 box12133_11_gram41
private theorem box12133_11_gram29_checked : box12133_11_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram29_run box12133_11_gram29_left_eq box12133_11_gram29_right_eq box12133_11_gram30_checked box12133_11_gram41_checked

def box12133_11_gram3 : Tree 12 := .split 1 0x4081 1 10 (71177256309250) box12133_11_gram4 box12133_11_gram29
private theorem box12133_11_gram3_checked : box12133_11_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram3_run box12133_11_gram3_left_eq box12133_11_gram3_right_eq box12133_11_gram4_checked box12133_11_gram29_checked

def box12133_11_gram2 : Tree 12 := .split 0 0x0 4 8 (101517968705586) box12133_11_gram3 box12133_11_gram82
private theorem box12133_11_gram2_checked : box12133_11_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram2_run box12133_11_gram2_left_eq box12133_11_gram2_right_eq box12133_11_gram3_checked box12133_11_gram82_checked

def box12133_11_gram86 : Tree 12 := .split 0 0x0 4 8 (63506969555342) box12133_11_gram87 box12133_11_gram132
private theorem box12133_11_gram86_checked : box12133_11_gram86.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram85_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram86_run box12133_11_gram86_left_eq box12133_11_gram86_right_eq box12133_11_gram87_checked box12133_11_gram132_checked

def box12133_11_gram145 : Tree 12 := .split 1 0x8431 4 8 (67061368043269) box12133_11_gram146 box12133_11_gram155
private theorem box12133_11_gram145_checked : box12133_11_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram85_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram145_run box12133_11_gram145_left_eq box12133_11_gram145_right_eq box12133_11_gram146_checked box12133_11_gram155_checked

def box12133_11_gram85 : Tree 12 := .split 0 0x0 1 8 (163571857746970) box12133_11_gram86 box12133_11_gram145
private theorem box12133_11_gram85_checked : box12133_11_gram85.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram84_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram85_run box12133_11_gram85_left_eq box12133_11_gram85_right_eq box12133_11_gram86_checked box12133_11_gram145_checked

def box12133_11_gram184 : Tree 12 := .split 0 0x0 1 8 (163571857746970) box12133_11_gram185 box12133_11_gram226
private theorem box12133_11_gram184_checked : box12133_11_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram84_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram184_run box12133_11_gram184_left_eq box12133_11_gram184_right_eq box12133_11_gram185_checked box12133_11_gram226_checked

def box12133_11_gram84 : Tree 12 := .split 0 0x0 1 10 (71177256309250) box12133_11_gram85 box12133_11_gram184
private theorem box12133_11_gram84_checked : box12133_11_gram84.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram83_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram84_run box12133_11_gram84_left_eq box12133_11_gram84_right_eq box12133_11_gram85_checked box12133_11_gram184_checked

def box12133_11_gram83 : Tree 12 := .split 0 0x0 4 8 (101517968705586) box12133_11_gram84 box12133_11_gram245
private theorem box12133_11_gram83_checked : box12133_11_gram83.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram83_run box12133_11_gram83_left_eq box12133_11_gram83_right_eq box12133_11_gram84_checked box12133_11_gram245_checked

def box12133_11_gram1 : Tree 12 := .split 0 0x0 1 8 (118922601472234) box12133_11_gram2 box12133_11_gram83
private theorem box12133_11_gram1_checked : box12133_11_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram1_run box12133_11_gram1_left_eq box12133_11_gram1_right_eq box12133_11_gram2_checked box12133_11_gram83_checked

def box12133_11_gram246 : Tree 12 := .split 2 0x91a451a4 1 8 (118922601472234) box12133_11_gram247 box12133_11_gram290
private theorem box12133_11_gram246_checked : box12133_11_gram246.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram246_run box12133_11_gram246_left_eq box12133_11_gram246_right_eq box12133_11_gram247_checked box12133_11_gram290_checked

def box12133_11_gram0 : Tree 12 := .split 19 0x612021303210213032102130321021303210213032102130321084b9a89587b3b083b1732130 1 10 (116858542213402) box12133_11_gram1 box12133_11_gram246
private theorem box12133_11_gram0_checked : box12133_11_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_start = true :=
  Tree.checkToFrom_split_eq box12133_11_gram0_run box12133_11_gram0_left_eq box12133_11_gram0_right_eq box12133_11_gram1_checked box12133_11_gram246_checked

def box12133_11 : CoherenceTree 12 := .box box12133_11_gram0

theorem box12133_11_checked : box12133_11.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12133_11_gram0)
    box12133_11_start_eq box12133_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
