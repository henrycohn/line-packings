module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram131
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram136
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram153
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram170
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram185
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram200
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram221
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram232
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram235
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.box27679_10_gram246

/-! # Gram checks for row 27679 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_10_gram15 : Tree 12 := .split 0 0x0 1 7 (-61520626331366) box27679_10_gram16 box27679_10_gram35
private theorem box27679_10_gram15_checked : box27679_10_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram15_run box27679_10_gram15_left_eq box27679_10_gram15_right_eq box27679_10_gram16_checked box27679_10_gram35_checked

def box27679_10_gram1 : Tree 12 := .split 4 0x4395549364315431 1 7 (-98635533798481) box27679_10_gram2 box27679_10_gram15
private theorem box27679_10_gram1_checked : box27679_10_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram1_run box27679_10_gram1_left_eq box27679_10_gram1_right_eq box27679_10_gram2_checked box27679_10_gram15_checked

def box27679_10_gram80 : Tree 12 := .split 0 0x0 3 4 (156392964869026) box27679_10_gram81 box27679_10_gram94
private theorem box27679_10_gram80_checked : box27679_10_gram80.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram70_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram80_run box27679_10_gram80_left_eq box27679_10_gram80_right_eq box27679_10_gram81_checked box27679_10_gram94_checked

def box27679_10_gram70 : Tree 12 := .split 1 0xb384 1 7 (-117192987532039) box27679_10_gram71 box27679_10_gram80
private theorem box27679_10_gram70_checked : box27679_10_gram70.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram70_run box27679_10_gram70_left_eq box27679_10_gram70_right_eq box27679_10_gram71_checked box27679_10_gram80_checked

def box27679_10_gram54 : Tree 12 := .split 0 0x0 3 4 (146566628438877) box27679_10_gram55 box27679_10_gram70
private theorem box27679_10_gram54_checked : box27679_10_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram54_run box27679_10_gram54_left_eq box27679_10_gram54_right_eq box27679_10_gram55_checked box27679_10_gram70_checked

def box27679_10_gram52 : Tree 12 := .split 5 0x32102173914340313210 1 7 (-135750441265597) box27679_10_gram53 box27679_10_gram54
private theorem box27679_10_gram52_checked : box27679_10_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram52_run box27679_10_gram52_left_eq box27679_10_gram52_right_eq box27679_10_gram53_checked box27679_10_gram54_checked

def box27679_10_gram51 : Tree 12 := .split 1 0x7341 3 4 (166219301299176) box27679_10_gram52 box27679_10_gram107
private theorem box27679_10_gram51_checked : box27679_10_gram51.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram51_run box27679_10_gram51_left_eq box27679_10_gram51_right_eq box27679_10_gram52_checked box27679_10_gram107_checked

def box27679_10_gram130 : Tree 12 := .split 5 0xb3849143904373414031 1 7 (-89356806931703) box27679_10_gram131 box27679_10_gram136
private theorem box27679_10_gram130_checked : box27679_10_gram130.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram122_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram130_run box27679_10_gram130_left_eq box27679_10_gram130_right_eq box27679_10_gram131_checked box27679_10_gram136_checked

def box27679_10_gram122 : Tree 12 := .split 0 0x0 3 4 (136740292008727) box27679_10_gram123 box27679_10_gram130
private theorem box27679_10_gram122_checked : box27679_10_gram122.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram121_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram122_run box27679_10_gram122_left_eq box27679_10_gram122_right_eq box27679_10_gram123_checked box27679_10_gram130_checked

def box27679_10_gram143 : Tree 12 := .split 3 0xa8b7b781b741 3 4 (136740292008727) box27679_10_gram144 box27679_10_gram153
private theorem box27679_10_gram143_checked : box27679_10_gram143.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram121_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram143_run box27679_10_gram143_left_eq box27679_10_gram143_right_eq box27679_10_gram144_checked box27679_10_gram153_checked

def box27679_10_gram121 : Tree 12 := .split 4 0xb193914364315431 1 7 (-80078080064924) box27679_10_gram122 box27679_10_gram143
private theorem box27679_10_gram121_checked : box27679_10_gram121.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram120_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram121_run box27679_10_gram121_left_eq box27679_10_gram121_right_eq box27679_10_gram122_checked box27679_10_gram143_checked

def box27679_10_gram169 : Tree 12 := .split 0 0x0 3 4 (156392964869026) box27679_10_gram170 box27679_10_gram185
private theorem box27679_10_gram169_checked : box27679_10_gram169.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram168_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram169_run box27679_10_gram169_left_eq box27679_10_gram169_right_eq box27679_10_gram170_checked box27679_10_gram185_checked

def box27679_10_gram168 : Tree 12 := .split 3 0xb384b1939143 1 7 (-80078080064924) box27679_10_gram169 box27679_10_gram200
private theorem box27679_10_gram168_checked : box27679_10_gram168.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram120_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram168_run box27679_10_gram168_left_eq box27679_10_gram168_right_eq box27679_10_gram169_checked box27679_10_gram200_checked

def box27679_10_gram120 : Tree 12 := .split 0 0x0 3 4 (146566628438877) box27679_10_gram121 box27679_10_gram168
private theorem box27679_10_gram120_checked : box27679_10_gram120.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram119_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram120_run box27679_10_gram120_left_eq box27679_10_gram120_right_eq box27679_10_gram121_checked box27679_10_gram168_checked

def box27679_10_gram220 : Tree 12 := .split 10 0xa187a8b7b781b7415493b1939143b04390434031 1 7 (-42963172597808) box27679_10_gram221 box27679_10_gram232
private theorem box27679_10_gram220_checked : box27679_10_gram220.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram219_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram220_run box27679_10_gram220_left_eq box27679_10_gram220_right_eq box27679_10_gram221_checked box27679_10_gram232_checked

def box27679_10_gram219 : Tree 12 := .split 0 0x0 3 4 (146566628438877) box27679_10_gram220 box27679_10_gram235
private theorem box27679_10_gram219_checked : box27679_10_gram219.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram119_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram219_run box27679_10_gram219_left_eq box27679_10_gram219_right_eq box27679_10_gram220_checked box27679_10_gram235_checked

def box27679_10_gram119 : Tree 12 := .split 2 0xb0838043 1 7 (-61520626331366) box27679_10_gram120 box27679_10_gram219
private theorem box27679_10_gram119_checked : box27679_10_gram119.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram118_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram119_run box27679_10_gram119_left_eq box27679_10_gram119_right_eq box27679_10_gram120_checked box27679_10_gram219_checked

def box27679_10_gram118 : Tree 12 := .split 0 0x0 3 4 (166219301299176) box27679_10_gram119 box27679_10_gram246
private theorem box27679_10_gram118_checked : box27679_10_gram118.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram118_run box27679_10_gram118_left_eq box27679_10_gram118_right_eq box27679_10_gram119_checked box27679_10_gram246_checked

def box27679_10_gram50 : Tree 12 := .split 1 0xb384 1 7 (-98635533798481) box27679_10_gram51 box27679_10_gram118
private theorem box27679_10_gram50_checked : box27679_10_gram50.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram50_run box27679_10_gram50_left_eq box27679_10_gram50_right_eq box27679_10_gram51_checked box27679_10_gram118_checked

def box27679_10_gram0 : Tree 12 := .split 5 0xb1847563716385312130 3 4 (126913955578578) box27679_10_gram1 box27679_10_gram50
private theorem box27679_10_gram0_checked : box27679_10_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_start = true :=
  Tree.checkToFrom_split_eq box27679_10_gram0_run box27679_10_gram0_left_eq box27679_10_gram0_right_eq box27679_10_gram1_checked box27679_10_gram50_checked

def box27679_10 : CoherenceTree 12 := .box box27679_10_gram0

theorem box27679_10_checked : box27679_10.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27679_10_gram0)
    box27679_10_start_eq box27679_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
