module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box15.box22007_15_gram104

/-! # Gram checks for row 22007 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22007_15_gram3 : Tree 12 := .split 2 0x60727420 1 2 (88202709849727) box22007_15_gram4 box22007_15_gram19
private theorem box22007_15_gram3_checked : box22007_15_gram3.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box22007_15_gram3_run box22007_15_gram3_left_eq box22007_15_gram3_right_eq box22007_15_gram4_checked box22007_15_gram19_checked

def box22007_15_gram36 : Tree 12 := .split 4 0x8632827150217120 0 7 (179851839140271) box22007_15_gram37 box22007_15_gram46
private theorem box22007_15_gram36_checked : box22007_15_gram36.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box22007_15_gram36_run box22007_15_gram36_left_eq box22007_15_gram36_right_eq box22007_15_gram37_checked box22007_15_gram46_checked

def box22007_15_gram34 : Tree 12 := .split 1 0x7420 1 2 (73336734543803) box22007_15_gram35 box22007_15_gram36
private theorem box22007_15_gram34_checked : box22007_15_gram34.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box22007_15_gram34_run box22007_15_gram34_left_eq box22007_15_gram34_right_eq box22007_15_gram35_checked box22007_15_gram36_checked

def box22007_15_gram56 : Tree 12 := .split 11 0x42767460405154215476427674604051542165206072 1 2 (80769722196765) box22007_15_gram57 box22007_15_gram60
private theorem box22007_15_gram56_checked : box22007_15_gram56.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box22007_15_gram56_run box22007_15_gram56_left_eq box22007_15_gram56_right_eq box22007_15_gram57_checked box22007_15_gram60_checked

def box22007_15_gram66 : Tree 12 := .split 87 0xa586a086a2b5a065a284843240514321a640a586a08654764276a2b58532827174514051542180217460a640a586a08654764276867585328132827174514051542180217460a640a086547642768675a06585328132827174514051542180217460a58654764276b265a68484328132b781827174514051b82154214321b69074607520652042768675b175b765b0656572617285328132b7818271745140517521542153215021746071203210 0 7 (204724354564577) box22007_15_gram67 box22007_15_gram70
private theorem box22007_15_gram66_checked : box22007_15_gram66.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box22007_15_gram66_run box22007_15_gram66_left_eq box22007_15_gram66_right_eq box22007_15_gram67_checked box22007_15_gram70_checked

def box22007_15_gram65 : Tree 12 := .split 6 0xb152b265b690b06565206072 1 2 (80769722196765) box22007_15_gram66 box22007_15_gram73
private theorem box22007_15_gram65_checked : box22007_15_gram65.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box22007_15_gram65_run box22007_15_gram65_left_eq box22007_15_gram65_right_eq box22007_15_gram66_checked box22007_15_gram73_checked

def box22007_15_gram55 : Tree 12 := .split 3 0x745150217120 0 7 (199749851479716) box22007_15_gram56 box22007_15_gram65
private theorem box22007_15_gram55_checked : box22007_15_gram55.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box22007_15_gram55_run box22007_15_gram55_left_eq box22007_15_gram55_right_eq box22007_15_gram56_checked box22007_15_gram65_checked

def box22007_15_gram53 : Tree 12 := .split 3 0x863282717120 1 2 (73336734543803) box22007_15_gram54 box22007_15_gram55
private theorem box22007_15_gram53_checked : box22007_15_gram53.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box22007_15_gram53_run box22007_15_gram53_left_eq box22007_15_gram53_right_eq box22007_15_gram54_checked box22007_15_gram55_checked

def box22007_15_gram33 : Tree 12 := .split 5 0x65425432532143213210 0 7 (189800845309994) box22007_15_gram34 box22007_15_gram53
private theorem box22007_15_gram33_checked : box22007_15_gram33.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box22007_15_gram33_run box22007_15_gram33_left_eq box22007_15_gram33_right_eq box22007_15_gram34_checked box22007_15_gram53_checked

def box22007_15_gram81 : Tree 12 := .split 5 0x86726072827174207120 1 2 (98152901325997) box22007_15_gram82 box22007_15_gram89
private theorem box22007_15_gram81_checked : box22007_15_gram81.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram80_left = true :=
  Tree.checkToFrom_split_eq box22007_15_gram81_run box22007_15_gram81_left_eq box22007_15_gram81_right_eq box22007_15_gram82_checked box22007_15_gram89_checked

def box22007_15_gram96 : Tree 12 := .split 4 0x8632827173207120 1 2 (98152901325997) box22007_15_gram97 box22007_15_gram104
private theorem box22007_15_gram96_checked : box22007_15_gram96.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram80_right = true :=
  Tree.checkToFrom_split_eq box22007_15_gram96_run box22007_15_gram96_left_eq box22007_15_gram96_right_eq box22007_15_gram97_checked box22007_15_gram104_checked

def box22007_15_gram80 : Tree 12 := .split 7 0x6542543243212130321021303210 0 7 (189800845309994) box22007_15_gram81 box22007_15_gram96
private theorem box22007_15_gram80_checked : box22007_15_gram80.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box22007_15_gram80_run box22007_15_gram80_left_eq box22007_15_gram80_right_eq box22007_15_gram81_checked box22007_15_gram96_checked

def box22007_15_gram32 : Tree 12 := .split 0 0x0 1 2 (88202709849727) box22007_15_gram33 box22007_15_gram80
private theorem box22007_15_gram32_checked : box22007_15_gram32.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box22007_15_gram32_run box22007_15_gram32_left_eq box22007_15_gram32_right_eq box22007_15_gram33_checked box22007_15_gram80_checked

def box22007_15_gram2 : Tree 12 := .split 5 0x21533210215321303210 0 7 (169902832970549) box22007_15_gram3 box22007_15_gram32
private theorem box22007_15_gram2_checked : box22007_15_gram2.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box22007_15_gram2_run box22007_15_gram2_left_eq box22007_15_gram2_right_eq box22007_15_gram3_checked box22007_15_gram32_checked

def box22007_15_gram0 : Tree 12 := .split 13 0x2153213032102153213032102153321021538531946021303210 0 7 (130106808291660) box22007_15_gram1 box22007_15_gram2
private theorem box22007_15_gram0_checked : box22007_15_gram0.checkToFrom row22007Orientation.signs (fun _ => false) box22007_15_start = true :=
  Tree.checkToFrom_split_eq box22007_15_gram0_run box22007_15_gram0_left_eq box22007_15_gram0_right_eq box22007_15_gram1_checked box22007_15_gram2_checked

def box22007_15 : CoherenceTree 12 := .box box22007_15_gram0

theorem box22007_15_checked : box22007_15.withAngles row22007Pattern row22007Orientation.signs row22007Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22007Pattern) (s := row22007Orientation.signs) (cuts := row22007Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box22007_15_gram0)
    box22007_15_start_eq box22007_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
