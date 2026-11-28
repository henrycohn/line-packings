module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.box22706_13_gram120

/-! # Gram checks for row 22706 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22706_13_gram17 : Tree 12 := .split 27 0xb296b9a260526540b296b9a2b29692a3b9a2a94092a390a36490a940b2a690a3a25332a0a940a640a253a051a3416490a15443514051 0 5 (200919752232830) box22706_13_gram18 box22706_13_gram19
private theorem box22706_13_gram17_checked : box22706_13_gram17.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram17_run box22706_13_gram17_left_eq box22706_13_gram17_right_eq box22706_13_gram18_checked box22706_13_gram19_checked

def box22706_13_gram16 : Tree 12 := .split 4 0xa732a253a3515310 4 5 (82589868822128) box22706_13_gram17 box22706_13_gram24
private theorem box22706_13_gram16_checked : box22706_13_gram16.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram16_run box22706_13_gram16_left_eq box22706_13_gram16_right_eq box22706_13_gram17_checked box22706_13_gram24_checked

def box22706_13_gram8 : Tree 12 := .split 1 0xa154 0 5 (192879518630087) box22706_13_gram9 box22706_13_gram16
private theorem box22706_13_gram8_checked : box22706_13_gram8.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram8_run box22706_13_gram8_left_eq box22706_13_gram8_right_eq box22706_13_gram9_checked box22706_13_gram16_checked

def box22706_13_gram47 : Tree 12 := .split 8 0xa73275326490a253a351405132505310 4 5 (102952311494152) box22706_13_gram48 box22706_13_gram59
private theorem box22706_13_gram47_checked : box22706_13_gram47.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram47_run box22706_13_gram47_left_eq box22706_13_gram47_right_eq box22706_13_gram48_checked box22706_13_gram59_checked

def box22706_13_gram35 : Tree 12 := .split 1 0xa154 0 5 (192879518630087) box22706_13_gram36 box22706_13_gram47
private theorem box22706_13_gram35_checked : box22706_13_gram35.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram35_run box22706_13_gram35_left_eq box22706_13_gram35_right_eq box22706_13_gram36_checked box22706_13_gram47_checked

def box22706_13_gram7 : Tree 12 := .split 0 0x0 4 5 (92771090158140) box22706_13_gram8 box22706_13_gram35
private theorem box22706_13_gram7_checked : box22706_13_gram7.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram7_run box22706_13_gram7_left_eq box22706_13_gram7_right_eq box22706_13_gram8_checked box22706_13_gram35_checked

def box22706_13_gram3 : Tree 12 := .split 3 0xa341a1544351 0 5 (176799051424601) box22706_13_gram4 box22706_13_gram7
private theorem box22706_13_gram3_checked : box22706_13_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram3_run box22706_13_gram3_left_eq box22706_13_gram3_right_eq box22706_13_gram4_checked box22706_13_gram7_checked

def box22706_13_gram1 : Tree 12 := .split 9 0x213032102153a2512130321095a4a1542153 4 5 (72408647486116) box22706_13_gram2 box22706_13_gram3
private theorem box22706_13_gram1_checked : box22706_13_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram1_run box22706_13_gram1_left_eq box22706_13_gram1_right_eq box22706_13_gram2_checked box22706_13_gram3_checked

def box22706_13_gram84 : Tree 12 := .split 4 0x7532a35132505310 4 5 (122356058917445) box22706_13_gram85 box22706_13_gram92
private theorem box22706_13_gram84_checked : box22706_13_gram84.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram76_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram84_run box22706_13_gram84_left_eq box22706_13_gram84_right_eq box22706_13_gram85_checked box22706_13_gram92_checked

def box22706_13_gram76 : Tree 12 := .split 3 0xa354a1544351 0 5 (192879518630087) box22706_13_gram77 box22706_13_gram84
private theorem box22706_13_gram76_checked : box22706_13_gram76.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram76_run box22706_13_gram76_left_eq box22706_13_gram76_right_eq box22706_13_gram77_checked box22706_13_gram84_checked

def box22706_13_gram107 : Tree 12 := .split 1 0x5310 4 5 (140801111092006) box22706_13_gram108 box22706_13_gram115
private theorem box22706_13_gram107_checked : box22706_13_gram107.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram101_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram107_run box22706_13_gram107_left_eq box22706_13_gram107_right_eq box22706_13_gram108_checked box22706_13_gram115_checked

def box22706_13_gram101 : Tree 12 := .split 5 0x9541a240a15491434351 0 5 (192879518630087) box22706_13_gram102 box22706_13_gram107
private theorem box22706_13_gram101_checked : box22706_13_gram101.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram101_run box22706_13_gram101_left_eq box22706_13_gram101_right_eq box22706_13_gram102_checked box22706_13_gram107_checked

def box22706_13_gram75 : Tree 12 := .split 1 0xa051 4 5 (131578585004726) box22706_13_gram76 box22706_13_gram101
private theorem box22706_13_gram75_checked : box22706_13_gram75.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram71_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram75_run box22706_13_gram75_left_eq box22706_13_gram75_right_eq box22706_13_gram76_checked box22706_13_gram101_checked

def box22706_13_gram71 : Tree 12 := .split 5 0x9541a3416490a1544051 0 5 (176799051424601) box22706_13_gram72 box22706_13_gram75
private theorem box22706_13_gram71_checked : box22706_13_gram71.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram71_run box22706_13_gram71_left_eq box22706_13_gram71_right_eq box22706_13_gram72_checked box22706_13_gram75_checked

def box22706_13_gram118 : Tree 12 := .split 186 0x548797857194957497544253914375328571537143514051954150314390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975480939853425391437532857153714351405195414390324084305487978571949574975442539143753285715371435140519541439032408430548797857194957497544253914375328571537143518051405195414390324084305487978571949574975442539143753285715371435180514051954143903240843054879785719495749754753285715371435140519541439032408430548797857194975442539143753243514051954143903240843054879785957442539143435140519541a34143909140843054879785437595744051954191408430 0 5 (180706480054534) box22706_13_gram119 box22706_13_gram120
private theorem box22706_13_gram118_checked : box22706_13_gram118.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram118_run box22706_13_gram118_left_eq box22706_13_gram118_right_eq box22706_13_gram119_checked box22706_13_gram120_checked

def box22706_13_gram70 : Tree 12 := .split 14 0x54877532439084303210437521534051213032105487843021534390 4 5 (150023637179287) box22706_13_gram71 box22706_13_gram118
private theorem box22706_13_gram70_checked : box22706_13_gram70.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram70_run box22706_13_gram70_left_eq box22706_13_gram70_right_eq box22706_13_gram71_checked box22706_13_gram118_checked

def box22706_13_gram0 : Tree 12 := .split 11 0x50315021213032102153857153717351325185312130 4 5 (113133532830165) box22706_13_gram1 box22706_13_gram70
private theorem box22706_13_gram0_checked : box22706_13_gram0.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_start = true :=
  Tree.checkToFrom_split_eq box22706_13_gram0_run box22706_13_gram0_left_eq box22706_13_gram0_right_eq box22706_13_gram1_checked box22706_13_gram70_checked

def box22706_13 : CoherenceTree 12 := .box box22706_13_gram0

theorem box22706_13_checked : box22706_13.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22706Pattern) (s := row22706Orientation.signs) (cuts := row22706Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box22706_13_gram0)
    box22706_13_start_eq box22706_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
