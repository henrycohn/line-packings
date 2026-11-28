module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram126
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram141
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram148
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram157
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram173
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram181
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram184
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram188
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram197
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram199
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram204
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram209
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15.box22706_15_gram214

/-! # Gram checks for row 22706 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22706_15_gram23 : Tree 12 := .split 48 0xb29671a4a754735492a390a36193b9a263a2b1a261526052a73275326490a940a6406540b296915492a390a3a2532153b9a295626352605232a06490a9406540b29692a390a3a253b9a2a051a34132a06490a9407354a154a054914343514051 0 5 (206164987581367) box22706_15_gram24 box22706_15_gram25
private theorem box22706_15_gram23_checked : box22706_15_gram23.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram23_run box22706_15_gram23_left_eq box22706_15_gram23_right_eq box22706_15_gram24_checked box22706_15_gram25_checked

def box22706_15_gram21 : Tree 12 := .split 34 0x95626052753264906540b296735492a390a3b9a260527532a940b29692a390a3b9a2a940b29692a390a3a253b9a2a34132a06490a940a3514351a0514051215065405310 4 5 (76924756192203) box22706_15_gram22 box22706_15_gram23
private theorem box22706_15_gram21_checked : box22706_15_gram21.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram21_run box22706_15_gram21_left_eq box22706_15_gram21_right_eq box22706_15_gram22_checked box22706_15_gram23_checked

def box22706_15_gram17 : Tree 12 := .split 30 0xb29690a3b9a26052a9406540b296b9a2b29690a38073b9a26490a940b2a670a4a75492a390a3a25332a0a690a94090a3a253a051a341a15443514051 0 5 (202631117513296) box22706_15_gram18 box22706_15_gram21
private theorem box22706_15_gram17_checked : box22706_15_gram17.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram17_run box22706_15_gram17_left_eq box22706_15_gram17_right_eq box22706_15_gram18_checked box22706_15_gram21_checked

def box22706_15_gram28 : Tree 12 := .split 6 0x807370a4a754a05164904051 0 5 (202631117513296) box22706_15_gram29 box22706_15_gram36
private theorem box22706_15_gram28_checked : box22706_15_gram28.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram28_run box22706_15_gram28_left_eq box22706_15_gram28_right_eq box22706_15_gram29_checked box22706_15_gram36_checked

def box22706_15_gram16 : Tree 12 := .split 4 0xa732a253a3515310 4 5 (81721519816127) box22706_15_gram17 box22706_15_gram28
private theorem box22706_15_gram16_checked : box22706_15_gram16.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram16_run box22706_15_gram16_left_eq box22706_15_gram16_right_eq box22706_15_gram17_checked box22706_15_gram28_checked

def box22706_15_gram8 : Tree 12 := .split 4 0xa3414375a1547532 0 5 (195563377377153) box22706_15_gram9 box22706_15_gram16
private theorem box22706_15_gram8_checked : box22706_15_gram8.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram8_run box22706_15_gram8_left_eq box22706_15_gram8_right_eq box22706_15_gram9_checked box22706_15_gram16_checked

def box22706_15_gram48 : Tree 12 := .split 7 0x6490a75360527532805165405310 4 5 (100908574311821) box22706_15_gram49 box22706_15_gram56
private theorem box22706_15_gram48_checked : box22706_15_gram48.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram48_run box22706_15_gram48_left_eq box22706_15_gram48_right_eq box22706_15_gram49_checked box22706_15_gram56_checked

def box22706_15_gram68 : Tree 12 := .split 0 0x0 0 5 (202631117513296) box22706_15_gram69 box22706_15_gram76
private theorem box22706_15_gram68_checked : box22706_15_gram68.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram68_run box22706_15_gram68_left_eq box22706_15_gram68_right_eq box22706_15_gram69_checked box22706_15_gram76_checked

def box22706_15_gram91 : Tree 12 := .split 1 0x5310 4 5 (105705337935745) box22706_15_gram92 box22706_15_gram95
private theorem box22706_15_gram91_checked : box22706_15_gram91.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram83_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram91_run box22706_15_gram91_left_eq box22706_15_gram91_right_eq box22706_15_gram92_checked box22706_15_gram95_checked

def box22706_15_gram83 : Tree 12 := .split 4 0x807370a4a754a054 0 5 (202631117513296) box22706_15_gram84 box22706_15_gram91
private theorem box22706_15_gram83_checked : box22706_15_gram83.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram83_run box22706_15_gram83_left_eq box22706_15_gram83_right_eq box22706_15_gram84_checked box22706_15_gram91_checked

def box22706_15_gram67 : Tree 12 := .split 6 0xa7537532a351a05132505310 4 5 (100908574311821) box22706_15_gram68 box22706_15_gram83
private theorem box22706_15_gram67_checked : box22706_15_gram67.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram67_run box22706_15_gram67_left_eq box22706_15_gram67_right_eq box22706_15_gram68_checked box22706_15_gram83_checked

def box22706_15_gram47 : Tree 12 := .split 4 0xa341649043514051 0 5 (195563377377153) box22706_15_gram48 box22706_15_gram67
private theorem box22706_15_gram47_checked : box22706_15_gram47.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram47_run box22706_15_gram47_left_eq box22706_15_gram47_right_eq box22706_15_gram48_checked box22706_15_gram67_checked

def box22706_15_gram7 : Tree 12 := .split 0 0x0 4 5 (91315047063974) box22706_15_gram8 box22706_15_gram47
private theorem box22706_15_gram7_checked : box22706_15_gram7.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram7_run box22706_15_gram7_left_eq box22706_15_gram7_right_eq box22706_15_gram8_checked box22706_15_gram47_checked

def box22706_15_gram3 : Tree 12 := .split 1 0xa154 0 5 (181427897104867) box22706_15_gram4 box22706_15_gram7
private theorem box22706_15_gram3_checked : box22706_15_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram3_run box22706_15_gram3_left_eq box22706_15_gram3_right_eq box22706_15_gram4_checked box22706_15_gram7_checked

def box22706_15_gram1 : Tree 12 := .split 5 0x2130321095a421533210 4 5 (72127992568280) box22706_15_gram2 box22706_15_gram3
private theorem box22706_15_gram1_checked : box22706_15_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram1_run box22706_15_gram1_left_eq box22706_15_gram1_right_eq box22706_15_gram2_checked box22706_15_gram3_checked

def box22706_15_gram107 : Tree 12 := .split 7 0x6490a7436052a351805165405310 4 5 (119102371233177) box22706_15_gram108 box22706_15_gram115
private theorem box22706_15_gram107_checked : box22706_15_gram107.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram106_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram107_run box22706_15_gram107_left_eq box22706_15_gram107_right_eq box22706_15_gram108_checked box22706_15_gram115_checked

def box22706_15_gram125 : Tree 12 := .split 7 0x807370a4a754a154a054a7434051 0 5 (202631117513296) box22706_15_gram126 box22706_15_gram133
private theorem box22706_15_gram125_checked : box22706_15_gram125.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram124_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram125_run box22706_15_gram125_left_eq box22706_15_gram125_right_eq box22706_15_gram126_checked box22706_15_gram133_checked

def box22706_15_gram140 : Tree 12 := .split 8 0x807370a4a754a743a351a051a1544051 0 5 (202631117513296) box22706_15_gram141 box22706_15_gram148
private theorem box22706_15_gram140_checked : box22706_15_gram140.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram124_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram140_run box22706_15_gram140_left_eq box22706_15_gram140_right_eq box22706_15_gram141_checked box22706_15_gram148_checked

def box22706_15_gram124 : Tree 12 := .split 3 0x7532a3515310 4 5 (119102371233177) box22706_15_gram125 box22706_15_gram140
private theorem box22706_15_gram124_checked : box22706_15_gram124.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram106_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram124_run box22706_15_gram124_left_eq box22706_15_gram124_right_eq box22706_15_gram125_checked box22706_15_gram140_checked

def box22706_15_gram106 : Tree 12 := .split 3 0xa341a1544351 0 5 (195563377377153) box22706_15_gram107 box22706_15_gram124
private theorem box22706_15_gram106_checked : box22706_15_gram106.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram105_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram106_run box22706_15_gram106_left_eq box22706_15_gram106_right_eq box22706_15_gram107_checked box22706_15_gram124_checked

def box22706_15_gram156 : Tree 12 := .split 17 0xa795978575326490a94032109143605273514351a051805140512150954065405310 4 5 (136302910580194) box22706_15_gram157 box22706_15_gram166
private theorem box22706_15_gram156_checked : box22706_15_gram156.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram155_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram156_run box22706_15_gram156_left_eq box22706_15_gram156_right_eq box22706_15_gram157_checked box22706_15_gram166_checked

def box22706_15_gram180 : Tree 12 := .split 15 0xb2836490b4603210b0989853a253a743954390438271a351435121505310 4 5 (132002775743440) box22706_15_gram181 box22706_15_gram184
private theorem box22706_15_gram180_checked : box22706_15_gram180.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram172_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram180_run box22706_15_gram180_left_eq box22706_15_gram180_right_eq box22706_15_gram181_checked box22706_15_gram184_checked

def box22706_15_gram172 : Tree 12 := .split 9 0x8073709497859754a354a154435140519541 0 5 (202631117513296) box22706_15_gram173 box22706_15_gram180
private theorem box22706_15_gram172_checked : box22706_15_gram172.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram171_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram172_run box22706_15_gram172_left_eq box22706_15_gram172_right_eq box22706_15_gram173_checked box22706_15_gram180_checked

def box22706_15_gram193 : Tree 12 := .split 129 0xb296b0646593b083b3a263526042b781b571b9a0b4a06490b1a7b296b0646593b083b3a26042b781b9a0b4a064906340b1a7b296b064b083b3a26042b781b9a0b4a0b1a7b296b064b083b173b3a2b9a0b4a0b296b064b083b3a2b9a0b4a06490b0a6b296b9a5b583b083b3a2b0a2b0426042b781b5718571b4a06490a640b1a7b296b9a5b1a57194b583b0836042b781b57185716490b3a7b1a7b1a5a79597857194b5836042b781857192a06490b7a8b3a7b1a7b4a5b1a5a895a79597857194b583a2534253b3a2604275326490a940a2403210b7a8a895a795a395a0959785b2839853a2534253954391439043b3a275328271a3514351a2514051325021505310 4 5 (140603045416948) box22706_15_gram194 box22706_15_gram197
private theorem box22706_15_gram193_checked : box22706_15_gram193.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram187_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram193_run box22706_15_gram193_left_eq box22706_15_gram193_right_eq box22706_15_gram194_checked box22706_15_gram197_checked

def box22706_15_gram187 : Tree 12 := .split 19 0x80738571a94071947094b2838271a0513240a0959785a7549754a354a1544253405195419540 0 5 (202631117513296) box22706_15_gram188 box22706_15_gram193
private theorem box22706_15_gram187_checked : box22706_15_gram187.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram171_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram187_run box22706_15_gram187_left_eq box22706_15_gram187_right_eq box22706_15_gram188_checked box22706_15_gram193_checked

def box22706_15_gram171 : Tree 12 := .split 3 0x914343519540 4 5 (136302910580194) box22706_15_gram172 box22706_15_gram187
private theorem box22706_15_gram171_checked : box22706_15_gram171.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram155_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram171_run box22706_15_gram171_left_eq box22706_15_gram171_right_eq box22706_15_gram172_checked box22706_15_gram187_checked

def box22706_15_gram155 : Tree 12 := .split 1 0xa240 0 5 (195563377377153) box22706_15_gram156 box22706_15_gram171
private theorem box22706_15_gram155_checked : box22706_15_gram155.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram105_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram155_run box22706_15_gram155_left_eq box22706_15_gram155_right_eq box22706_15_gram156_checked box22706_15_gram171_checked

def box22706_15_gram105 : Tree 12 := .split 1 0xa051 4 5 (127702640906686) box22706_15_gram106 box22706_15_gram155
private theorem box22706_15_gram105_checked : box22706_15_gram105.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram101_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram105_run box22706_15_gram105_left_eq box22706_15_gram105_right_eq box22706_15_gram106_checked box22706_15_gram155_checked

def box22706_15_gram101 : Tree 12 := .split 5 0x6490a15440519541a341 0 5 (181427897104867) box22706_15_gram102 box22706_15_gram105
private theorem box22706_15_gram101_checked : box22706_15_gram101.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram100_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram101_run box22706_15_gram101_left_eq box22706_15_gram101_right_eq box22706_15_gram102_checked box22706_15_gram105_checked

def box22706_15_gram203 : Tree 12 := .split 5 0x71a4a7549754a1549541 0 5 (197610527989787) box22706_15_gram204 box22706_15_gram209
private theorem box22706_15_gram203_checked : box22706_15_gram203.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram202_left = true :=
  Tree.checkToFrom_split_eq box22706_15_gram203_run box22706_15_gram203_left_eq box22706_15_gram203_right_eq box22706_15_gram204_checked box22706_15_gram209_checked

def box22706_15_gram202 : Tree 12 := .split 0 0x0 4 5 (160097655717503) box22706_15_gram203 box22706_15_gram214
private theorem box22706_15_gram202_checked : box22706_15_gram202.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram198_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram202_run box22706_15_gram202_left_eq box22706_15_gram202_right_eq box22706_15_gram203_checked box22706_15_gram214_checked

def box22706_15_gram198 : Tree 12 := .split 151 0x548797857194957497548073425391437532857153714351405195415031439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754807342539143753285715371435140519541439032408430548797857194709495749754425391437532435140519541439032408430548797859574425391434351405195414390843054879785847595744051954143908430548797859574805140519541439084305487978595748073753240519541439084305487405184305487978540519541a341439095408430 0 5 (185522198330136) box22706_15_gram199 box22706_15_gram202
private theorem box22706_15_gram198_checked : box22706_15_gram198.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram100_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram198_run box22706_15_gram198_left_eq box22706_15_gram198_right_eq box22706_15_gram199_checked box22706_15_gram202_checked

def box22706_15_gram100 : Tree 12 := .split 19 0xa142215340513210548791408430213032104375215375324051439021303210215321303210 4 5 (144903180253703) box22706_15_gram101 box22706_15_gram198
private theorem box22706_15_gram100_checked : box22706_15_gram100.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box22706_15_gram100_run box22706_15_gram100_left_eq box22706_15_gram100_right_eq box22706_15_gram101_checked box22706_15_gram198_checked

def box22706_15_gram0 : Tree 12 := .split 11 0x50315021213032102153857154715371735185312130 4 5 (110502101559669) box22706_15_gram1 box22706_15_gram100
private theorem box22706_15_gram0_checked : box22706_15_gram0.checkToFrom row22706Orientation.signs (fun _ => false) box22706_15_start = true :=
  Tree.checkToFrom_split_eq box22706_15_gram0_run box22706_15_gram0_left_eq box22706_15_gram0_right_eq box22706_15_gram1_checked box22706_15_gram100_checked

def box22706_15 : CoherenceTree 12 := .box box22706_15_gram0

theorem box22706_15_checked : box22706_15.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22706Pattern) (s := row22706Orientation.signs) (cuts := row22706Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box22706_15_gram0)
    box22706_15_start_eq box22706_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
