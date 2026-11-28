module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Box08

/-! # Ordered-face row 26394

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26394 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box26394_0) (box26394_1)) (.split (208221114021707) (.split (207482242207841) (box26394_2) (.split (207851678114774) (box26394_3) (box26394_4))) (.split (208959985835573) (.split (208590549928640) (box26394_5) (box26394_6)) (.split (209329421742506) (box26394_7) (box26394_8))))

theorem tree26394_checked : tree26394.withAngles row26394Pattern row26394Orientation.signs row26394Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26394_0_checked box26394_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26394_2_checked (CoherenceTree.withAngles_split_of box26394_3_checked box26394_4_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26394_5_checked box26394_6_checked) (CoherenceTree.withAngles_split_of box26394_7_checked box26394_8_checked))))

def case26394 : FaceCase 12 Order12.bounds tab12 where
  index := 26394
  code := ⟨"12 bcd,adef,agh,aieb,bdGj,bkl,clE,cJKi,dhKL,eHk,fjHI,fIg",12,0x85001a10008100404000408400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0xaa49025,0x1d233,0x99d5635,0xe9a5845,0xd449e55,0x86de065,0x11b31275,0xb468a4,0xac2eb4,0x566e3,0x42ae3,0x522f3,0x4a8f3]⟩
  orientation := row26394Orientation
  cuts := row26394Cuts
  tree := tree26394
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26394_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
