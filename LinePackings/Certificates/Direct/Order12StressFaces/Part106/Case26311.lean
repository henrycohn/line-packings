module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26311Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26311Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26311Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26311Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26311Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26311Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26311Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26311Box07

/-! # Ordered-face row 26311

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26311 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box26311_0) (box26311_1)) (.split (208221114021707) (.split (207482242207841) (box26311_2) (box26311_3)) (.split (208959985835573) (.split (208590549928640) (box26311_4) (box26311_5)) (.split (209329421742506) (box26311_6) (box26311_7))))

theorem tree26311_checked : tree26311.withAngles row26311Pattern row26311Orientation.signs row26311Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26311_0_checked box26311_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26311_2_checked box26311_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26311_4_checked box26311_5_checked) (CoherenceTree.withAngles_split_of box26311_6_checked box26311_7_checked))))

def case26311 : FaceCase 12 Order12.bounds tab12 where
  index := 26311
  code := ⟨"12 bcd,adef,agh,aieb,bdGHj,bjk,ckE,cEl,dlK,eLf,fIg,hJi",12,0x250000850000500004008408400444145,[0x8ca28406,0xd0b38806,0x8c03,0x1c613,0x6bab4a16,0xafbc4e16,0x20c23,0x549024,0x1d233,0x4cd634,0x725844,0x6a1e54,0x86d6065,0x11a31275,0x95de84,0x75a694,0x148de4a5,0x13b42ab5]⟩
  orientation := row26311Orientation
  cuts := row26311Cuts
  tree := tree26311
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26311_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
