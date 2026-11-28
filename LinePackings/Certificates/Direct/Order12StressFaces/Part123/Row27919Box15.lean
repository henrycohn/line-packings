module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram149
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram163
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram174
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram181
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.box27919_15_gram182

/-! # Gram checks for row 27919 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_15_gram36 : Tree 12 := .split 4 0x85b2827332707031 1 7 (-82698042254575) box27919_15_gram37 box27919_15_gram44
private theorem box27919_15_gram36_checked : box27919_15_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram36_run box27919_15_gram36_left_eq box27919_15_gram36_right_eq box27919_15_gram37_checked box27919_15_gram44_checked

def box27919_15_gram26 : Tree 12 := .split 2 0x43755471 3 7 (40875873201484) box27919_15_gram27 box27919_15_gram36
private theorem box27919_15_gram26_checked : box27919_15_gram26.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram26_run box27919_15_gram26_left_eq box27919_15_gram26_right_eq box27919_15_gram27_checked box27919_15_gram36_checked

def box27919_15_gram10 : Tree 12 := .split 1 0x9783 1 7 (-93262376314769) box27919_15_gram11 box27919_15_gram26
private theorem box27919_15_gram10_checked : box27919_15_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram10_run box27919_15_gram10_left_eq box27919_15_gram10_right_eq box27919_15_gram11_checked box27919_15_gram26_checked

def box27919_15_gram53 : Tree 12 := .split 1 0x9783 1 7 (-103826710374963) box27919_15_gram54 box27919_15_gram61
private theorem box27919_15_gram53_checked : box27919_15_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram53_run box27919_15_gram53_left_eq box27919_15_gram53_right_eq box27919_15_gram54_checked box27919_15_gram61_checked

def box27919_15_gram68 : Tree 12 := .split 9 0x321097839853213032108573534143713271 1 7 (-103826710374963) box27919_15_gram69 box27919_15_gram74
private theorem box27919_15_gram68_checked : box27919_15_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram68_run box27919_15_gram68_left_eq box27919_15_gram68_right_eq box27919_15_gram69_checked box27919_15_gram74_checked

def box27919_15_gram52 : Tree 12 := .split 9 0x435050212130b17585b2b781547182713271 3 7 (62874875697249) box27919_15_gram53 box27919_15_gram68
private theorem box27919_15_gram52_checked : box27919_15_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram52_run box27919_15_gram52_left_eq box27919_15_gram52_right_eq box27919_15_gram53_checked box27919_15_gram68_checked

def box27919_15_gram86 : Tree 12 := .split 3 0x854197838173 1 7 (-82698042254575) box27919_15_gram87 box27919_15_gram96
private theorem box27919_15_gram86_checked : box27919_15_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram85_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram86_run box27919_15_gram86_left_eq box27919_15_gram86_right_eq box27919_15_gram87_checked box27919_15_gram96_checked

def box27919_15_gram107 : Tree 12 := .split 6 0x917397839853854181739753 1 7 (-82698042254575) box27919_15_gram108 box27919_15_gram123
private theorem box27919_15_gram107_checked : box27919_15_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram107_run box27919_15_gram107_left_eq box27919_15_gram107_right_eq box27919_15_gram108_checked box27919_15_gram123_checked

def box27919_15_gram85 : Tree 12 := .split 3 0x437554715371 3 7 (62874875697249) box27919_15_gram86 box27919_15_gram107
private theorem box27919_15_gram85_checked : box27919_15_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram85_run box27919_15_gram85_left_eq box27919_15_gram85_right_eq box27919_15_gram86_checked box27919_15_gram107_checked

def box27919_15_gram51 : Tree 12 := .split 0 0x0 1 7 (-93262376314769) box27919_15_gram52 box27919_15_gram85
private theorem box27919_15_gram51_checked : box27919_15_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram51_run box27919_15_gram51_left_eq box27919_15_gram51_right_eq box27919_15_gram52_checked box27919_15_gram85_checked

def box27919_15_gram9 : Tree 12 := .split 0 0x0 3 7 (51875374449367) box27919_15_gram10 box27919_15_gram51
private theorem box27919_15_gram9_checked : box27919_15_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram9_run box27919_15_gram9_left_eq box27919_15_gram9_right_eq box27919_15_gram10_checked box27919_15_gram51_checked

def box27919_15_gram8 : Tree 12 := .split 0 0x0 1 7 (-72133708194380) box27919_15_gram9 box27919_15_gram134
private theorem box27919_15_gram8_checked : box27919_15_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram8_run box27919_15_gram8_left_eq box27919_15_gram8_right_eq box27919_15_gram9_checked box27919_15_gram134_checked

def box27919_15_gram148 : Tree 12 := .split 6 0x435098759783857397535371 1 7 (-82698042254575) box27919_15_gram149 box27919_15_gram156
private theorem box27919_15_gram148_checked : box27919_15_gram148.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram147_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram148_run box27919_15_gram148_left_eq box27919_15_gram148_right_eq box27919_15_gram149_checked box27919_15_gram156_checked

def box27919_15_gram147 : Tree 12 := .split 0 0x0 3 7 (84873878193014) box27919_15_gram148 box27919_15_gram163
private theorem box27919_15_gram147_checked : box27919_15_gram147.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram137_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram147_run box27919_15_gram147_left_eq box27919_15_gram147_right_eq box27919_15_gram148_checked box27919_15_gram163_checked

def box27919_15_gram137 : Tree 12 := .split 0 0x0 1 7 (-93262376314769) box27919_15_gram138 box27919_15_gram147
private theorem box27919_15_gram137_checked : box27919_15_gram137.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram136_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram137_run box27919_15_gram137_left_eq box27919_15_gram137_right_eq box27919_15_gram138_checked box27919_15_gram147_checked

def box27919_15_gram136 : Tree 12 := .split 5 0x5021985385b282713271 3 7 (95873379440897) box27919_15_gram137 box27919_15_gram174
private theorem box27919_15_gram136_checked : box27919_15_gram136.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram135_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram136_run box27919_15_gram136_left_eq box27919_15_gram136_right_eq box27919_15_gram137_checked box27919_15_gram174_checked

def box27919_15_gram135 : Tree 12 := .split 0 0x0 1 7 (-72133708194380) box27919_15_gram136 box27919_15_gram181
private theorem box27919_15_gram135_checked : box27919_15_gram135.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram135_run box27919_15_gram135_left_eq box27919_15_gram135_right_eq box27919_15_gram136_checked box27919_15_gram181_checked

def box27919_15_gram7 : Tree 12 := .split 0 0x0 3 7 (73874376945132) box27919_15_gram8 box27919_15_gram135
private theorem box27919_15_gram7_checked : box27919_15_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27919_15_gram7_run box27919_15_gram7_left_eq box27919_15_gram7_right_eq box27919_15_gram8_checked box27919_15_gram135_checked

def box27919_15_gram1 : Tree 12 := .split 0 0x0 1 7 (-114391044435157) box27919_15_gram2 box27919_15_gram7
private theorem box27919_15_gram1_checked : box27919_15_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram1_run box27919_15_gram1_left_eq box27919_15_gram1_right_eq box27919_15_gram2_checked box27919_15_gram7_checked

def box27919_15_gram0 : Tree 12 := .split 6 0x321092b585b2b15282712150 3 7 (117872381936662) box27919_15_gram1 box27919_15_gram182
private theorem box27919_15_gram0_checked : box27919_15_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_start = true :=
  Tree.checkToFrom_split_eq box27919_15_gram0_run box27919_15_gram0_left_eq box27919_15_gram0_right_eq box27919_15_gram1_checked box27919_15_gram182_checked

def box27919_15 : CoherenceTree 12 := .box box27919_15_gram0

theorem box27919_15_checked : box27919_15.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27919_15_gram0)
    box27919_15_start_eq box27919_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
