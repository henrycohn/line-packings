module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Box09

/-! # Ordered-face row 21945

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21945 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box21945_0) (.split (206004498580110) (box21945_1) (box21945_2))) (.split (208221114021707) (.split (207482242207841) (box21945_3) (.split (207851678114774) (box21945_4) (box21945_5))) (.split (208959985835573) (.split (208590549928640) (box21945_6) (box21945_7)) (.split (209329421742506) (box21945_8) (box21945_9))))

theorem tree21945_checked : tree21945.withAngles row21945Pattern row21945Orientation.signs row21945Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21945_0_checked (CoherenceTree.withAngles_split_of box21945_1_checked box21945_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21945_3_checked (CoherenceTree.withAngles_split_of box21945_4_checked box21945_5_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21945_6_checked box21945_7_checked) (CoherenceTree.withAngles_split_of box21945_8_checked box21945_9_checked))))

def case21945 : FaceCase 12 Order12.bounds tab12 where
  index := 21945
  code := ⟨"12 bcd,adef,afgh,aijb,bGHk,blc,cJEh,cgEi,dhK,dLG,eIl,fkJ",12,0x601000804002040404048408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0xab51025,0x79b1235,0x9add635,0xc9d9445,0x39843,0xbbc9a55,0x35e53,0x12bd6065,0x11a5a675,0x3da83,0xa45e84,0x31c93,0x742a94]⟩
  orientation := row21945Orientation
  cuts := row21945Cuts
  tree := tree21945
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21945_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
