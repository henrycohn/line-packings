module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Box15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Box15

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row10673Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bijk,clI,cJKh,dgL,dFje,eiGk,ejGl,fkH",12,0x421001084012100094041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x440c24,0x3c5234,0xc9c5445,0xb849a55,0x105ddc65,0xfb2a275,0x4a083,0x52483,0x46693,0x4ea93,0x566c3,0x75eac4,0xa59ed4,0x4a8d3]⟩

def row10673Orientation : OrientationData 12 := .signed 0x4184700000000000000000408010000000000044600c00000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,13,8,20,0⟩,⟨0,18,20,22,0⟩,⟨0,11,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,12,16,8,2⟩,⟨13,19,18,20,8⟩,⟨18,5,13,15,1⟩,⟨11,7,7,17,3⟩,⟨8,14,17,19,4⟩,⟨8,16,19,12,4⟩,⟨1,17,12,14,0⟩,⟨10,4,23,11,1⟩,⟨10,9,11,16,5⟩,⟨5,3,1,7,3⟩,⟨14,15,9,19,17⟩]

def row10673Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨8, [2, 16, 18, 20], 2⟩,
    .sector ⟨16, [6, 11, 18, 8], 2⟩,
    .sector ⟨18, [16, 13, 20, 8], 1⟩,
    .sector ⟨18, [16, 13, 20, 8], 2⟩,
    .fan ⟨20,8,18,13⟩]

def tree10673 : CoherenceTree 12 := .split (206743370393976) (.box (.close 4 0x30414380408686a4)) (.box (.close 7 0x3041438040866084403186a44391))

set_option maxHeartbeats 2000000 in
theorem tree10673_checked : tree10673.withAngles (PackedGram.pattern row10673Code.edges)
    (row10673Orientation : OrientationData 12).signs row10673Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case10673 : FaceCase 12 Order12.bounds tab12 where
  index := 10673
  code := row10673Code
  orientation := row10673Orientation
  cuts := row10673Cuts
  tree := tree10673
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10673_checked

def tree10678 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box10678_0) (.split (204896190859312) (box10678_1) (box10678_2))) (.split (206004498580110) (.split (205635062673177) (box10678_3) (box10678_4)) (.split (206373934487043) (box10678_5) (box10678_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box10678_7) (box10678_8)) (.split (207851678114774) (box10678_9) (box10678_10))) (.split (208959985835573) (.split (208590549928640) (box10678_11) (box10678_12)) (.split (209329421742506) (box10678_13) (box10678_14))))

theorem tree10678_checked : tree10678.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10678_0_checked (CoherenceTree.withAngles_split_of box10678_1_checked box10678_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10678_3_checked box10678_4_checked) (CoherenceTree.withAngles_split_of box10678_5_checked box10678_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10678_7_checked box10678_8_checked) (CoherenceTree.withAngles_split_of box10678_9_checked box10678_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10678_11_checked box10678_12_checked) (CoherenceTree.withAngles_split_of box10678_13_checked box10678_14_checked))))

def case10678 : FaceCase 12 Order12.bounds tab12 where
  index := 10678
  code := ⟨"12 bcd,ade,afg,ahib,bijk,clI,cJh,dgKL,dFje,eiG,eHl,fkH",12,0x421000204012100094041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x440c24,0x3c5234,0xc9c5445,0xb849a55,0x105ddc65,0xfb2a275,0x4a083,0x147b6485,0x46693,0x1363aa95,0x5eae3,0x52cf3]⟩
  orientation := row10678Orientation
  cuts := row10678Cuts
  tree := tree10678
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10678_checked

def row10679Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bijk,clI,cJh,dgKL,dFje,eiGk,ejHl,fkH",12,0x421001204012100094041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x440c24,0x3c5234,0xc9c5445,0xb849a55,0x105ddc65,0xfb2a275,0x4a083,0x52483,0x46693,0x4ea93,0x7566c4,0x951ed4,0x5eae3,0x52cf3]⟩

def row10679Orientation : OrientationData 12 := .signed 0xa490e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002881040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051031c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004184700000000000000000408010000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,13,8,20,0⟩,⟨0,19,20,22,0⟩,⟨0,11,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,12,16,8,2⟩,⟨13,17,18,20,8⟩,⟨11,7,7,17,3⟩,⟨11,5,15,7,1⟩,⟨8,14,17,19,4⟩,⟨8,16,19,12,4⟩,⟨10,18,14,23,6⟩,⟨10,4,23,11,1⟩,⟨10,9,11,16,5⟩,⟨7,3,7,3,1⟩,⟨14,15,9,19,17⟩]

def row10679Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨8, [2, 16, 18, 20], 2⟩,
    .sector ⟨8, [2, 16, 18, 20], 3⟩,
    .sector ⟨14, [6, 12, 21, 23], 2⟩,
    .sector ⟨16, [6, 11, 18, 8], 2⟩,
    .fan ⟨18,20,8,16⟩]

def tree10679 : CoherenceTree 12 := .split (206743370393976) (.box (.close 3 0x304143a843a9)) (.box (.split 2 0x43a9a193 3 4 (92942171597226) (.close 7 0x319893a491a481a4a184a1838143) (.close 2 0x304143a8)))

set_option maxHeartbeats 2000000 in
theorem tree10679_checked : tree10679.withAngles (PackedGram.pattern row10679Code.edges)
    (row10679Orientation : OrientationData 12).signs row10679Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case10679 : FaceCase 12 Order12.bounds tab12 where
  index := 10679
  code := row10679Code
  orientation := row10679Orientation
  cuts := row10679Cuts
  tree := tree10679
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10679_checked

def row10682Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bijk,clI,cJh,dgL,dFje,eiGk,ejl,fkH",12,0x421001004012100094041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x440c24,0x3c5234,0xc9c5445,0xb849a55,0x105ddc65,0xfb2a275,0x4a083,0x52483,0x46693,0x4ea93,0xebd66c5,0x12a59ed5]⟩

def row10682Orientation : OrientationData 12 := .signed 0x6288900000000000000000000000000000000000000000000000000000001840080000000000000000000000000000000000000000000000000404504000000000004184700000000000000000408010000000000044600c00000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,13,8,20,0⟩,⟨0,17,20,22,0⟩,⟨0,11,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,12,16,8,2⟩,⟨17,5,13,15,1⟩,⟨17,9,18,13,5⟩,⟨11,7,7,17,3⟩,⟨8,14,17,19,4⟩,⟨8,16,19,12,4⟩,⟨10,4,23,11,1⟩,⟨5,3,1,7,3⟩,⟨14,15,9,19,17⟩]

def row10682Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨8, [2, 16, 18, 20], 2⟩,
    .sector ⟨14, [6, 12, 23], 1⟩,
    .sector ⟨16, [6, 11, 18, 8], 1⟩,
    .sector ⟨16, [6, 11, 18, 8], 2⟩,
    .sector ⟨16, [6, 11, 18, 8], 3⟩,
    .sector ⟨16, [11, 18, 8, 6], 2⟩,
    .sector ⟨18, [8, 16, 13, 20], 2⟩,
    .sector ⟨18, [16, 13, 20, 8], 1⟩,
    .sector ⟨22, [10, 20, 15], 1⟩,
    .fan ⟨18,20,8,16⟩]

def tree10682 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.box (.split 20 0x6384605440318640431050a8a08460544031431050a8a08440314310a09390314031a39890834391 5 6 (81764992380524) (.close 9 0x635063404310406553645064605465404310) (.close 9 0x654065205064605450626052403165404310))) (.box (.split 17 0x50a8a08460544031431050a8a0844031431040314310a09390314031a39890834391 5 6 (82190869085758) (.close 12 0x438043606340431080654065638450646354605486406540) (.close 10 0x6450654065205064605450626052403165404310)))) (.split (206004498580110) (.box (.split 17 0x50a8a08460544031431050a8a0844031431040314310a09390314031a39890834391 5 6 (82589512411912) (.close 6 0x304143804065506460546540) (.close 8 0x60545062605265406054506260526540))) (.box (.split 19 0x50a8a08460544031431050a8a0844031431040314310a093903140314310a398908343914031 5 6 (82961906040268) (.close 6 0x304143804065506460546540) (.close 11 0x60545062605265406520605450626052403165404310))))) (.split (208221114021707) (.split (207482242207841) (.box (.split 18 0x60544031431050a8a084403143104031431040314310a09390314031a398439190414031 5 6 (83302597518929) (.close 6 0x304143804065506460546540) (.close 17 0x64304310406563845064605450626052864065406520605450626052403165404310))) (.box (.split 19 0x4031431050a8a08460544031431050a8a0844031431040314310a09390314031a39890834391 5 6 (83605514895536) (.close 6 0x304143804065506460546540) (.close 11 0x54606520506460545062605265406054506260526540)))) (.split (208959985835573) (.box (.split 21 0x50a8a08460544031431050a840314310a0844031431040314310403143104031a0939031a39890834391 5 6 (83863865402204) (.close 6 0x304143804065506460546540) (.close 16 0x6340431040656384506460528640654065206054506260526540605450626540))) (.split (209329421742506) (.box (.split 17 0x50a8a0844031431060544031431050a840314310a084a09390314031a39890834391 5 6 (79450458057235) (.close 5 0x84304310406550646540) (.close 12 0x645065406520506460545062605265406054506260526540))) (.box (.split 19 0x4031431050a8a08460544031431050a8a08440314310a093903140314310a398908343914031 5 6 (79473791863660) (.close 5 0x84304310406560546540) (.close 15 0x546065205064605450626052403165404310605450626052403165404310))))))

set_option maxHeartbeats 2000000 in
theorem tree10682_checked : tree10682.withAngles (PackedGram.pattern row10682Code.edges)
    (row10682Orientation : OrientationData 12).signs row10682Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case10682 : FaceCase 12 Order12.bounds tab12 where
  index := 10682
  code := row10682Code
  orientation := row10682Orientation
  cuts := row10682Cuts
  tree := tree10682
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10682_checked

def row10699Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bijk,clIJ,cJKh,dgL,dFje,eiFG,eGl,fkH",12,0x421000084012900094041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x440c24,0x3c5234,0x64d444,0x5c9a54,0x105ddc65,0xfb2a275,0x4a083,0xa36484,0x46693,0x9b2a94,0x4e2a3,0x424b3,0x75eac4,0xa59ed4]⟩

def row10699Orientation : OrientationData 12 := .signed 0x155101000001a1141000000000000000002510100000005101000000000000000000000068020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004184700000000000500204408010000000000044600c00000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,13,8,20,0⟩,⟨0,19,20,22,0⟩,⟨0,11,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,12,16,8,2⟩,⟨13,9,18,13,5⟩,⟨19,5,13,15,1⟩,⟨11,7,7,17,3⟩,⟨11,16,17,10,7⟩,⟨8,15,19,12,4⟩,⟨1,18,12,14,0⟩,⟨10,4,23,11,1⟩,⟨10,17,11,16,6⟩,⟨5,3,1,7,3⟩,⟨7,14,9,17,3⟩]

def row10699Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨8, [2, 16, 18, 20], 2⟩,
    .sector ⟨8, [16, 18, 20, 2], 2⟩,
    .sector ⟨10, [4, 22, 17, 19], 2⟩,
    .sector ⟨12, [4, 19, 21, 14], 2⟩,
    .sector ⟨16, [6, 11, 18, 8], 2⟩,
    .sector ⟨18, [16, 11, 13, 8], 2⟩,
    .sector ⟨22, [10, 20, 15], 1⟩,
    .fan ⟨18,8,16,11⟩]

def tree10699 : CoherenceTree 12 := .split (206743370393976) (.box (.close 10 0xa820a062a0424031a28642a54285a58260824391)) (.box (.split 14 0xa04240314310403143104031431042a54031a2864285a054a5824391 0 10 (-14375055845354) (.close 7 0x20866082862060a880a660a2a082) (.close 6 0xa820a286a04242a0a280a820)))

set_option maxHeartbeats 2000000 in
theorem tree10699_checked : tree10699.withAngles (PackedGram.pattern row10699Code.edges)
    (row10699Orientation : OrientationData 12).signs row10699Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case10699 : FaceCase 12 Order12.bounds tab12 where
  index := 10699
  code := row10699Code
  orientation := row10699Orientation
  cuts := row10699Cuts
  tree := tree10699
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10699_checked

def row10702Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bijk,clIJ,cJh,dgKL,dFje,eiFG,eHl,fkH",12,0x421000204012900094041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x440c24,0x3c5234,0x64d444,0x5c9a54,0x105ddc65,0xfb2a275,0x4a083,0x147b6485,0x46693,0x1363aa95,0x4e2a3,0x424b3,0x5eae3,0x52cf3]⟩

def row10702Orientation : OrientationData 12 := .signed 0x2510100000005101000000000000000000000068020400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000580308000001840080000000000041141148104000000000000000000000111141000000000000000004184700000122041500204408010000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,13,8,20,0⟩,⟨0,19,20,22,0⟩,⟨0,11,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,12,16,8,2⟩,⟨13,9,18,13,5⟩,⟨13,5,13,15,1⟩,⟨11,7,7,17,3⟩,⟨11,16,17,10,7⟩,⟨8,15,19,12,4⟩,⟨10,18,14,23,6⟩,⟨10,4,23,11,1⟩,⟨10,17,11,16,6⟩,⟨5,3,1,7,3⟩,⟨7,14,9,17,3⟩]

def row10702Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨8, [2, 16, 18, 20], 2⟩,
    .sector ⟨8, [16, 18, 20, 2], 2⟩,
    .sector ⟨10, [4, 22, 17, 19], 2⟩,
    .sector ⟨10, [4, 22, 17, 19], 3⟩,
    .sector ⟨14, [6, 12, 21, 23], 1⟩,
    .sector ⟨14, [6, 12, 21, 23], 2⟩,
    .sector ⟨14, [12, 21, 23, 6], 1⟩,
    .sector ⟨16, [6, 11, 18, 8], 2⟩,
    .sector ⟨18, [16, 11, 13, 8], 2⟩,
    .sector ⟨22, [10, 20, 15], 1⟩,
    .fan ⟨18,8,16,11⟩]

def tree10702 : CoherenceTree 12 := .split (206743370393976) (.box (.close 18 0x3210219592845142425132602130321063a85142a68032602130321063a8428551946082)) (.box (.split 5 0xa2854285a054a0834391 0 6 (147957077777592) (.split 5 0x4031a680431060824031 0 10 (-35378319115496) (.close 3 0x86a0a680a860) (.close 10 0x3041438040a2a082a04242a0a280a286a086a680)) (.close 5 0x86202086608280628620)))

set_option maxHeartbeats 2000000 in
theorem tree10702_checked : tree10702.withAngles (PackedGram.pattern row10702Code.edges)
    (row10702Orientation : OrientationData 12).signs row10702Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case10702 : FaceCase 12 Order12.bounds tab12 where
  index := 10702
  code := row10702Code
  orientation := row10702Orientation
  cuts := row10702Cuts
  tree := tree10702
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10702_checked

def row10707Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bijk,clIg,cfIJ,dJKL,dFGe,eGH,eHl,fkH",12,0x42100020400a100294001010401004145,[0x1156a20407,0xce9b0806,0x8c03,0x1c613,0xd35baca17,0xad93ce16,0x440c24,0x3c5234,0x31443,0x2da53,0x105ddc65,0xfb2a275,0x936084,0xa3e484,0x8b2694,0x9baa94,0x322a3,0x41ab3,0x5eae3,0x52cf3]⟩

def row10707Orientation : OrientationData 12 := .signed 0x2f574c00000156a04b5101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005147b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f243800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,13,8,20,0⟩,⟨0,19,20,22,0⟩,⟨0,11,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,12,16,8,2⟩,⟨13,5,18,15,1⟩,⟨11,7,7,17,3⟩,⟨11,16,17,10,7⟩,⟨1,14,12,19,0⟩,⟨1,15,19,14,0⟩,⟨10,18,14,23,6⟩,⟨10,4,23,11,1⟩,⟨10,17,11,16,6⟩,⟨5,3,1,7,3⟩,⟨5,9,13,5,1⟩]

def row10707Cuts : List (AngleCut 12) := [.sector ⟨12, [10, 17, 19, 4], 2⟩,
    .sector ⟨14, [19, 21, 23, 6], 2⟩,
    .sector ⟨16, [11, 13, 8, 6], 2⟩,
    .sector ⟨20, [8, 15, 22], 2⟩,
    .sector ⟨22, [10, 20, 15], 1⟩]

def tree10707 : CoherenceTree 12 := .split (206743370393976) (.box (.close 5 0x54baa594a97474bab495)) (.box (.close 11 0xb49595b4b95454b9b4a7b97474bab4a774ba74b9b495))

set_option maxHeartbeats 2000000 in
theorem tree10707_checked : tree10707.withAngles (PackedGram.pattern row10707Code.edges)
    (row10707Orientation : OrientationData 12).signs row10707Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case10707 : FaceCase 12 Order12.bounds tab12 where
  index := 10707
  code := row10707Code
  orientation := row10707Orientation
  cuts := row10707Cuts
  tree := tree10707
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10707_checked

def row10709Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bijk,clIg,cfIJ,dJL,dFGe,eGHk,ejl,fkH",12,0x42100100400a100294001010401004145,[0x1156a20407,0xce9b0806,0x8c03,0x1c613,0xd35baca17,0xad93ce16,0x440c24,0x3c5234,0x31443,0x2da53,0x105ddc65,0xfb2a275,0x936084,0x52483,0x8b2694,0x4ea93,0x322a3,0x41ab3,0xbd66e4,0x952cf4]⟩

def row10709Orientation : OrientationData 12 := .signed 0x628890000000000000000000000000000000004cc20800000580308000001840080000000000000000000000000000000000000000000000000404504000000000000000000000000000000000000000000003100200000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,13,8,20,0⟩,⟨0,19,20,22,0⟩,⟨0,11,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,12,16,8,2⟩,⟨19,5,18,15,1⟩,⟨11,7,7,17,3⟩,⟨11,16,17,10,7⟩,⟨1,14,12,19,0⟩,⟨1,18,19,14,0⟩,⟨10,4,23,11,1⟩,⟨10,17,11,16,6⟩,⟨5,3,1,7,3⟩,⟨5,9,13,5,1⟩,⟨14,15,9,19,12⟩]

def row10709Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨16, [6, 11, 13, 8], 2⟩,
    .fan ⟨12,4,10,17⟩]

def tree10709 : CoherenceTree 12 := .split (206743370393976) (.box (.split 0 0x0 0 6 (96914112117553) (.close 6 0x508250626052508660825062) (.close 4 0x6052608250626032))) (.box (.split 0 0x0 0 6 (92942171597226) (.close 15 0x608550626052508280525086608250628052508660828052506250866082) (.close 7 0x6520508660526082506260323260)))

set_option maxHeartbeats 2000000 in
theorem tree10709_checked : tree10709.withAngles (PackedGram.pattern row10709Code.edges)
    (row10709Orientation : OrientationData 12).signs row10709Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case10709 : FaceCase 12 Order12.bounds tab12 where
  index := 10709
  code := row10709Code
  orientation := row10709Orientation
  cuts := row10709Cuts
  tree := tree10709
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10709_checked

def row10731Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bijk,clJ,cJKh,dgKL,dje,eiFG,eGHl,fkH",12,0x421000284012900014041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x440c24,0x3c5234,0x64d444,0x5c9a54,0x2125ddc66,0x1f654e276,0x4a083,0xa36484,0x46693,0x9b2a94,0x3aac3,0x51ed3,0x5eae3,0x52cf3]⟩

def row10731Orientation : OrientationData 12 := .signed 0x156a04b510100000025a81000000000000000000000000000000000000000000000000000000000000085dcb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050ab04000000000000000000000000000000000b204100000000000000000000000000000000000000000000000000a364e000000a490e0000000000000000000000000000000000000000000000000000000000000000001d5644000000000000000000000000000000000000005146b8000000000000000000000155101000001a11410000000000000000025101288104051010000000000000000000000680204000005d092c000002125ac9410d4d092c000000000000000000000000000000000938cb00000000000000000000001b24380000008c9a400000000000000000000019a88900000000000000000000000000000000000000000000000000000000000000000000000000000000000838cb0000000000000000000000000000000000000000000000000000000000000000000000000000051031c0000000000000000000000000000000000000000000000000000000000000ce608730820000000398200000000000000000000000000000000000000000000000001219c20000000000000000000000000000000000000006288900000000000000000000000000000000000000000000580308000001840080000000000041141148104000000000000000000000111141404504000000000004184700000122041500204408010000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,13,8,20,0⟩,⟨0,19,20,22,0⟩,⟨0,11,22,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,12,16,8,2⟩,⟨13,9,18,13,5⟩,⟨13,17,13,20,8⟩,⟨11,7,7,17,3⟩,⟨11,14,17,19,7⟩,⟨11,5,15,7,1⟩,⟨8,15,19,12,4⟩,⟨1,16,12,14,0⟩,⟨10,18,14,23,6⟩,⟨10,4,23,11,1⟩,⟨7,3,7,3,1⟩]

def row10731Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 16, 18, 20], 2⟩,
    .sector ⟨8, [2, 16, 18, 20], 3⟩,
    .sector ⟨8, [16, 18, 20, 2], 2⟩,
    .sector ⟨10, [4, 22, 19], 1⟩,
    .sector ⟨10, [22, 19, 4], 1⟩,
    .sector ⟨12, [4, 19, 21, 14], 1⟩,
    .sector ⟨12, [4, 19, 21, 14], 2⟩,
    .sector ⟨12, [4, 19, 21, 14], 3⟩,
    .sector ⟨12, [19, 21, 14, 4], 2⟩,
    .sector ⟨14, [6, 12, 21, 23], 1⟩,
    .sector ⟨14, [6, 12, 21, 23], 2⟩,
    .sector ⟨14, [6, 12, 21, 23], 3⟩,
    .sector ⟨16, [6, 18, 8], 1⟩,
    .sector ⟨18, [8, 16, 11, 13], 2⟩,
    .sector ⟨18, [16, 11, 13, 8], 1⟩,
    .sector ⟨18, [16, 11, 13, 8], 2⟩,
    .sector ⟨20, [8, 13, 15, 22], 1⟩,
    .sector ⟨20, [8, 13, 15, 22], 2⟩,
    .sector ⟨20, [8, 13, 15, 22], 3⟩,
    .sector ⟨22, [10, 20, 15], 1⟩,
    .sector ⟨22, [10, 20, 15], 2⟩,
    .fan ⟨20,13,15,22⟩]

def tree10731 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.box (.split 13 0x9271213032104398938421303210a9b672b65194439121303210 4 6 (-124476518019740) (.close 16 0x2195517475425142729142919271213032a88295854050424031439842969384) (.close 12 0x304143804098906292714031439897a693846084a9644031))) (.box (.split 17 0x43989271213032102130321090414031213032109387a9b672b68794519487934391 4 6 (-122875669871712) (.split 3 0x403143989384 4 6 (-164809520132844) (.close 16 0x9084905250425041403143984397519775b492a393a8b4a64296a986b476a964) (.close 21 0x51425421213032a842868295517482a38273514285403240439875b47594504293a8b4a674a64296a964)) (.close 32 0x729172616130213063a832a8639797a68295a89460846174a96492718540649797a66184a9648143506240314398649797a665a46594619493846084a9644031)))) (.split (208221114021707) (.split (207482242207841) (.box (.split 17 0x927140312130321043989384213032104398938463a8a9b672b65194439121303210 4 6 (-126473496829378) (.close 23 0x321032762195517475425142729192712130321032a8429682959271213032a88295854050424031439842969384) (.close 36 0x7291927172616130213063a832a8639797a6a296829592a4a8946184a964856482a38273814342a032a04398649797a687a64296a086a07665a4a8946594619493846084a9646480))) (.box (.split 29 0x439893844398938443989384927121303210439893842130321043989384904140312130321064ba4398b497a9b672b6b8765194439193719031 4 6 (-128786477074345) (.split 5 0x82958540504240314296 4 6 (-168503795548026) (.close 41 0x915251424271923132402130321032a84296a286829551742174725482a38273927132a08540213032a842b6429675b4b25492a38273a0425042a04182a993a8a19742b687a6b4a674a64296a9868694a964) (.close 19 0x312032a8829521749271854072b6b286428682a3827350423240b8a687a674a6429642768694)) (.close 43 0x4098809490629271726140316130213063a832a843986397439797a6a296829592a4a8946184a96485648273814342a032a093a84398649797a687a64296a096a086a07665a4a89465946194938490846084a9644031)))) (.split (208959985835573) (.box (.split 25 0x32104398938492712130321043982130321093842130321064ba4398b497a9b672b6b8768794759451944391937121303210 4 6 (-131277700279298) (.split 6 0x40314398b2a5a5b49384b4a6 4 6 (-170118843057436) (.close 81 0x97217240743021304310321032a8409882b672b6b286219570b4b074b254b054705482a3708390628062514250429271427140313240213032a860a872b64296b28692a382a343a2b0a28062a04282a0324032a860a842b64296a286b254725492a382a38273a04232a082a942968295517492a3a042403132a08540439842b675b4b2548793a0425042a04193a8a19742b6b8a687a6b4a674a64296a9868694a964) (.close 26 0x407343a2704272914271403143212130321032a84296a28682952174927185402130428682a382735042324074a6429642768694)) (.close 40 0x943193214321324042302130432032a8a28642868295a894a96492a382a3827340318540324043984397429650629271403142a093a84398649797a6a086a07665a4a894659493846084a96470834031))) (.split (209329421742506) (.box (.split 17 0x43989384879392712130321043986497a9b672b6b876b1949384b974439121303210 4 6 (-134601771407534) (.split 11 0x82958540b2a59384a542504240314398429642769384 4 6 (-171965596575020) (.close 37 0xa984a982927182a02130a82032a8a286a086725482a38273a042403132a060a8439842b6429675b475949274b254a042a04182a993a842b687a6b4a674a64296a986b4768694a194a964) (.close 44 0xa280a23032a8a286a086829560b4b05482a3b0a2a082a042504292714271b0418540324021304296a28642868295a894b17492a382a3b19382735042a0413240b387b8a687a6b4a674a64296a9864276a8948694a194a964)) (.close 52 0x312032a8219772b697a6a296b2868295a8948694a394a96492a382a08540324093a843986497b8a697a6a2964296a096a89490846084a9648273906250629271403142a0326093a863a843986497639797a687a6a086a07665a4a894659493846084a96470834031))) (.box (.split 21 0x92712130321043982130321093a89384213032104398b4976497a9b672b6b8769384a974439121303210 4 6 (-135900102039848) (.split 14 0x8295403185404398b2a5a5b49384504240314398b4a6429642769384 4 6 (-172799479844644) (.close 42 0x90a790847083a08290628062a04282a0a82092a860a842b64296a286a086b25492a382a38273a042403132a060a8439842b642969274b2548793a042a04182a993a842b687a6b4a674a64296a9868694a194a964) (.close 45 0x72917241423172402130321032a872b64296b286a28682952174705482a343a29271427185403240213072b64296b286a2864286829575b4a894759492a382a3827350423240b8a687a6b4a674a64296a9864276a8948694a964)) (.close 53 0x428082404230432032a8439797a674a64296a2868295a8948694a96492a3403182a042a08540324093a843986497439797a674a64296a096a086a894869490846084a964827390625062403164ba93a8439887a6b496a07642a565a4a894a594659493846084a9644031))))))

set_option maxHeartbeats 2000000 in
theorem tree10731_checked : tree10731.withAngles (PackedGram.pattern row10731Code.edges)
    (row10731Orientation : OrientationData 12).signs row10731Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case10731 : FaceCase 12 Order12.bounds tab12 where
  index := 10731
  code := row10731Code
  orientation := row10731Orientation
  cuts := row10731Cuts
  tree := tree10731
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10731_checked

def tree10732 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box10732_0) (box10732_1)) (.split (204896190859312) (box10732_2) (box10732_3))) (.split (206004498580110) (.split (205635062673177) (box10732_4) (box10732_5)) (.split (206373934487043) (box10732_6) (box10732_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box10732_8) (box10732_9)) (.split (207851678114774) (box10732_10) (box10732_11))) (.split (208959985835573) (.split (208590549928640) (box10732_12) (box10732_13)) (.split (209329421742506) (box10732_14) (box10732_15))))

theorem tree10732_checked : tree10732.withAngles row10732Pattern row10732Orientation.signs row10732Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10732_0_checked box10732_1_checked) (CoherenceTree.withAngles_split_of box10732_2_checked box10732_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10732_4_checked box10732_5_checked) (CoherenceTree.withAngles_split_of box10732_6_checked box10732_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10732_8_checked box10732_9_checked) (CoherenceTree.withAngles_split_of box10732_10_checked box10732_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10732_12_checked box10732_13_checked) (CoherenceTree.withAngles_split_of box10732_14_checked box10732_15_checked))))

def case10732 : FaceCase 12 Order12.bounds tab12 where
  index := 10732
  code := ⟨"12 bcd,ade,afg,ahib,bijk,clJ,cJKh,dgL,dje,eiFG,eGl,fkH",12,0x421000084012900014041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x440c24,0x3c5234,0x64d444,0x5c9a54,0x2125ddc66,0x1f654e276,0x4a083,0xa36484,0x46693,0x9b2a94,0x75eac4,0xa59ed4]⟩
  orientation := row10732Orientation
  cuts := row10732Cuts
  tree := tree10732
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10732_checked

def tree11070 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11070_0) (box11070_1)) (.split (204896190859312) (box11070_2) (box11070_3))) (.split (206004498580110) (.split (205635062673177) (box11070_4) (box11070_5)) (.split (206373934487043) (box11070_6) (box11070_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11070_8) (box11070_9)) (.split (207851678114774) (box11070_10) (box11070_11))) (.split (208959985835573) (.split (208590549928640) (box11070_12) (box11070_13)) (.split (209329421742506) (box11070_14) (box11070_15))))

theorem tree11070_checked : tree11070.withAngles row11070Pattern row11070Orientation.signs row11070Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11070_0_checked box11070_1_checked) (CoherenceTree.withAngles_split_of box11070_2_checked box11070_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11070_4_checked box11070_5_checked) (CoherenceTree.withAngles_split_of box11070_6_checked box11070_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11070_8_checked box11070_9_checked) (CoherenceTree.withAngles_split_of box11070_10_checked box11070_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11070_12_checked box11070_13_checked) (CoherenceTree.withAngles_split_of box11070_14_checked box11070_15_checked))))

def case11070 : FaceCase 12 Order12.bounds tab12 where
  index := 11070
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckHI,cJEl,dlF,dFj,eiG,eLf,gKh",12,0x814000014012100084021008401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x82dc64,0x7aa274,0xa5da84,0x36483,0x4d893,0x65aa94,0x7de8a4,0xad9cb4]⟩
  orientation := row11070Orientation
  cuts := row11070Cuts
  tree := tree11070
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11070_checked

def row11071Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,bjGk,ckHI,cJEl,dlFi,dhFj,eiG,eLf,gKh",12,0x814000014012100484021008401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x41c63,0x3e273,0xa5da84,0x36483,0x4d893,0x65aa94,0x45ea3,0x7de8a4,0xad9cb4,0x3a0b3]⟩

def row11071Orientation : OrientationData 12 := .unsigned

def row11071Cuts : List (AngleCut 12) := [.sector ⟨8, [18, 13, 20, 2], 2⟩,
    .sector ⟨10, [20, 15, 17, 4], 2⟩,
    .sector ⟨12, [19, 9, 22, 4], 2⟩,
    .sector ⟨14, [22, 11, 16, 6], 2⟩]

def tree11071 : CoherenceTree 12 := .split (206743370393976) (.box (.close 2 0xa9b8b9a8)) (.box (.close 4 0xa8b9b8a9a9b8b9a8))

set_option maxHeartbeats 2000000 in
theorem tree11071_checked : tree11071.withAngles (PackedGram.pattern row11071Code.edges)
    (row11071Orientation : OrientationData 12).signs row11071Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case11071 : FaceCase 12 Order12.bounds tab12 where
  index := 11071
  code := row11071Code
  orientation := row11071Orientation
  cuts := row11071Cuts
  tree := tree11071
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11071_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
