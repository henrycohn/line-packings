module

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.Bounds
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram6
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram10
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram14
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram15
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram16
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram20
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram27
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram36
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram45
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram50
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram59
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram67
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram76
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram89
public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box211.box211_gram90

/-! # Motion replay on coherence interval 211
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

def box211_gram13 : Tree 12 := .split 237 0xa6b84297b186b0a573946394a57492647154a86396438672b89173816381b871b071763197b08790b5907590a730a6b84297b186b0a5739463946094a5747154a86396438672b89173816381b871b071763197b08790b5907590a730a6b8b186b0a573946394a5747154a86396438672b89173816381b871b071763197b08790b5907590a730a6b8b186b0a57394a5747154a8638672b89173816381b871b0717631643197b08790b5907590a730a6b8b186b0a573946394a5747154a86396438672b89173816381b071763197b08790b5907590a730b186b0a56394a5747154964376438672b89173816381b071763197b08790b5907590a730a230b186b0a594856394a57471549283918376438672b89173816381b07176318431643197b08790b59075903280a730b186b0a581956394a57471549183964376438672b89173816381b0717631643197b08790b5907590a730b18694856394908396437643714370828672b89173816381b871b071763184316431803197b08790b1868195639491839083964371438672b89173816381b871b071b186b0a58195948591837643714370828672b89173817631843164318031503140313250b186819563949183805396437143867273816381435150418731763164314031 3 5 (-138686767944766) box211_gram14 box211_gram15
private theorem box211_gram13_checked : box211_gram13.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram9_right = true :=
  Tree.checkToFrom_split_eq box211_gram13_run box211_gram13_left_eq box211_gram13_right_eq box211_gram14_checked box211_gram15_checked

def box211_gram9 : Tree 12 := .split 31 0x819580959485639491837143867296817381638187317631843164314097819594858493918390837143738163818731843181958095b893985391539143 1 3 (34031916267094) box211_gram10 box211_gram13
private theorem box211_gram9_checked : box211_gram9.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram5_right = true :=
  Tree.checkToFrom_split_eq box211_gram9_run box211_gram9_left_eq box211_gram9_right_eq box211_gram10_checked box211_gram13_checked

def box211_gram5 : Tree 12 := .split 4 0x4351534150417310 3 5 (-142770664297626) box211_gram6 box211_gram9
private theorem box211_gram5_checked : box211_gram5.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram4_left = true :=
  Tree.checkToFrom_split_eq box211_gram5_run box211_gram5_left_eq box211_gram5_right_eq box211_gram6_checked box211_gram9_checked

def box211_gram4 : Tree 12 := .split 4 0xb3a5a153a0534053 1 3 (40505714751913) box211_gram5 box211_gram16
private theorem box211_gram4_checked : box211_gram4.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram3_left = true :=
  Tree.checkToFrom_split_eq box211_gram4_run box211_gram4_left_eq box211_gram4_right_eq box211_gram5_checked box211_gram16_checked

def box211_gram19 : Tree 12 := .split 1 0x9853 1 3 (40505714751913) box211_gram20 box211_gram27
private theorem box211_gram19_checked : box211_gram19.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram3_right = true :=
  Tree.checkToFrom_split_eq box211_gram19_run box211_gram19_left_eq box211_gram19_right_eq box211_gram20_checked box211_gram27_checked

def box211_gram3 : Tree 12 := .split 0 0x0 3 5 (-134602871591905) box211_gram4 box211_gram19
private theorem box211_gram3_checked : box211_gram3.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram2_left = true :=
  Tree.checkToFrom_split_eq box211_gram3_run box211_gram3_left_eq box211_gram3_right_eq box211_gram4_checked box211_gram19_checked

def box211_gram2 : Tree 12 := .split 0 0x0 1 3 (53453311721550) box211_gram3 box211_gram36
private theorem box211_gram2_checked : box211_gram2.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram1_left = true :=
  Tree.checkToFrom_split_eq box211_gram2_run box211_gram2_left_eq box211_gram2_right_eq box211_gram3_checked box211_gram36_checked

def box211_gram1 : Tree 12 := .split 6 0xb3a563a5a053534132503150 1 3 (79348505660824) box211_gram2 box211_gram45
private theorem box211_gram1_checked : box211_gram1.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram0_left = true :=
  Tree.checkToFrom_split_eq box211_gram1_run box211_gram1_left_eq box211_gram1_right_eq box211_gram2_checked box211_gram45_checked

def box211_gram49 : Tree 12 := .split 2 0x73106310 3 5 (-92525554253135) box211_gram50 box211_gram59
private theorem box211_gram49_checked : box211_gram49.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram48_left = true :=
  Tree.checkToFrom_split_eq box211_gram49_run box211_gram49_left_eq box211_gram49_right_eq box211_gram50_checked box211_gram59_checked

def box211_gram66 : Tree 12 := .split 2 0x63813281 3 5 (-92525554253135) box211_gram67 box211_gram76
private theorem box211_gram66_checked : box211_gram66.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram48_right = true :=
  Tree.checkToFrom_split_eq box211_gram66_run box211_gram66_left_eq box211_gram66_right_eq box211_gram67_checked box211_gram76_checked

def box211_gram48 : Tree 12 := .split 0 0x0 1 3 (70299397491032) box211_gram49 box211_gram66
private theorem box211_gram48_checked : box211_gram48.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram47_left = true :=
  Tree.checkToFrom_split_eq box211_gram48_run box211_gram48_left_eq box211_gram48_right_eq box211_gram49_checked box211_gram66_checked

def box211_gram47 : Tree 12 := .split 0 0x0 3 5 (-70869742096182) box211_gram48 box211_gram89
private theorem box211_gram47_checked : box211_gram47.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram46_left = true :=
  Tree.checkToFrom_split_eq box211_gram47_run box211_gram47_left_eq box211_gram47_right_eq box211_gram48_checked box211_gram89_checked

def box211_gram46 : Tree 12 := .split 0 0x0 1 3 (113040677199788) box211_gram47 box211_gram90
private theorem box211_gram46_checked : box211_gram46.checkToFrom (encodedSigns sides) (finish box211Bounds) box211_gram0_right = true :=
  Tree.checkToFrom_split_eq box211_gram46_run box211_gram46_left_eq box211_gram46_right_eq box211_gram47_checked box211_gram90_checked

def box211_gram0 : Tree 12 := .split 10 0x65a8409784a6a186b8a573943281759031909170 3 5 (-114181366410087) box211_gram1 box211_gram46
private theorem box211_gram0_checked : box211_gram0.checkToFrom (encodedSigns sides) (finish box211Bounds) box211Start = true :=
  Tree.checkToFrom_split_eq box211_gram0_run box211_gram0_left_eq box211_gram0_right_eq box211_gram1_checked box211_gram46_checked

def box211 : CoherenceTree 12 := .box box211_gram0

theorem box211_checked : box211.withAngles (PackedGram.pattern code.edges) (encodedSigns sides) cuts finish box211Bounds = true :=
  CoherenceTree.withAngles_box_of_eq box211Start_eq box211_gram0_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
