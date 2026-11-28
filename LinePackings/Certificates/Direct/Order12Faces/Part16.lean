module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case21476 : FaceCase 12 Order12.bounds tab12 where
  index := 21476
  code := ⟨"12 bcd,adef,afgh,aieb,bdijk,blc,cKh,cgji,dhje,eihL,eLG,fJK",12,0xa01000084014100414040400401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x55a6f6d1028,0x1d233,0x4d58e95d638,0xcad9445,0x39843,0xbbd1a55,0x35e53,0x22063,0x45273,0x4a083,0xa5e484,0x46693,0x9daa94,0x424e3,0x4e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨8, [2, 6, 16, 18, 20], 3⟩,
    .sector ⟨22, [10, 19, 21], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩,
    .fan ⟨16,18,8,6⟩,
    .fan ⟨18,8,16,14⟩]
  tree := .box (.close 7 0x9074705454939043908190418041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21481 : FaceCase 12 Order12.bounds tab12 where
  index := 21481
  code := ⟨"12 bcd,adef,afgh,aieb,bdijk,blgc,cfKh,cgi,dhLje,eiLk,ejG,fIJ",12,0x281001084010100414040410401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x55a2f6d1028,0x1d233,0x4d58e85d638,0x31443,0x39843,0x2da53,0x35e53,0x22063,0x45273,0x4a083,0x52483,0x46693,0x4ea93,0xcaceca5,0x17951ab5,0x4af03,0x5a713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 2⟩,
    .sector ⟨8, [2, 6, 16, 18, 20], 2⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨14, [12, 16, 4], 1⟩]
  tree := .box (.close 2 0x80618041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21482 : FaceCase 12 Order12.bounds tab12 where
  index := 21482
  code := ⟨"12 bcd,adef,afgh,aieb,bdijk,blgc,cfKh,cgji,dhe,ehL,eLG,fJK",12,0xa01000084004100414040410401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x55a6f6d1028,0x1d233,0x4d58e95d638,0x31443,0x39843,0x2da53,0x35e53,0x22063,0x45273,0x93a084,0xa5e484,0x8be694,0x9daa94,0x656ca4,0xbd1ab4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨14, [12, 18, 16, 4], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩]
  tree := .box (.close 2 0x80618041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21483 : FaceCase 12 Order12.bounds tab12 where
  index := 21483
  code := ⟨"12 bcd,adef,afgh,aieb,bdijk,blgc,cfKh,cgji,dhje,eihL,eLG,fJK",12,0xa01000084014100414040410401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x55a6f6d1028,0x1d233,0x4d58e95d638,0x31443,0x39843,0x2da53,0x35e53,0x22063,0x45273,0x4a083,0xa5e484,0x46693,0x9daa94,0x656ca4,0xbd1ab4,0x424e3,0x4e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 8, 2], 2⟩,
    .sector ⟨8, [2, 6, 16, 18, 20], 2⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨14, [12, 18, 16, 4], 2⟩]
  tree := .box (.close 2 0x80618041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21533 : FaceCase 12 Order12.bounds tab12 where
  index := 21533
  code := ⟨"12 bcd,adef,afgh,aieb,bdj,bkgc,cfJh,cgl,dlKj,eiKG,fLIJ,hKi",12,0x850002810012100004040410401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x552ef6c9028,0x1d233,0x4cd8eb55638,0x31443,0x39843,0x2da53,0x35e53,0x44a064,0x8cd274,0x64e8a4,0xac9ab4,0x4ab03,0x56d03,0x52713,0x5e913]⟩
  orientation := .signed 0x4c893c0000024812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006288b1a252000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,17,18,13,2⟩,⟨7,13,13,15,2⟩,⟨7,5,15,23,1⟩,⟨7,21,23,20,2⟩,⟨7,16,20,10,2⟩,⟨10,11,12,4,10⟩,⟨1,9,14,22,0⟩,⟨1,19,22,16,0⟩,⟨14,18,16,18,6⟩,⟨17,12,11,13,5⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨21,20,17,20,19⟩,⟨9,8,9,3,7⟩]
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨8, [2, 6, 18], 2⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨10, [20, 12, 4, 2], 2⟩,
    .sector ⟨12, [4, 10, 19, 14], 2⟩,
    .sector ⟨16, [6, 22, 21, 18], 2⟩,
    .sector ⟨16, [6, 22, 21, 18], 3⟩]
  tree := .box (.close 4 0x319493a232102165)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21567 : FaceCase 12 Order12.bounds tab12 where
  index := 21567
  code := ⟨"12 bcd,adef,afgh,aieb,bdj,bkgc,cflh,cgli,dhlK,eLk,fjI,gJih",12,0x254001810000100404040410401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0xaa49025,0x1d233,0x99d5635,0x31443,0x39843,0x2da53,0x35e53,0x44aed5d6068,0x8d14cb4d278,0x3acc3,0x5ded3,0x42ce3,0x5e2f3,0xaced04,0xbca914]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨12, [10, 22, 14, 4], 1⟩,
    .sector ⟨16, [6, 14, 22, 21], 1⟩,
    .sector ⟨16, [6, 14, 22, 21], 2⟩,
    .sector ⟨20, [10, 18, 17], 2⟩,
    .fan ⟨12,14,4,10⟩,
    .fan ⟨14,4,12,22⟩,
    .fan ⟨22,16,14,12⟩]
  tree := .box (.close 8 0x53b885b7b587b576b37553b2b5728561)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21687 : FaceCase 12 Order12.bounds tab12 where
  index := 21687
  code := ⟨"12 bcd,adef,afgh,aieb,bdjk,bgc,cfJKh,cgKl,dlj,eiG,eGHL,hKi",12,0x850000284012100004040410401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x53271bd1028,0x1d233,0x4d6d0935638,0x31443,0x39843,0x2da53,0x35e53,0x44a064,0x8cd274,0xa36484,0x9b2a94,0x3aac3,0x51ed3,0x5aae3,0x52ef3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨8, [2, 6, 18, 20], 2⟩,
    .sector ⟨8, [6, 18, 20, 2], 2⟩,
    .sector ⟨12, [4, 10, 19, 21, 14], 2⟩,
    .sector ⟨12, [19, 21, 14, 4, 10], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨14,4,12,21⟩]
  tree := .box (.close 7 0xa09690a4a094a043a06290629041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21688 : FaceCase 12 Order12.bounds tab12 where
  index := 21688
  code := ⟨"12 bcd,adef,afgh,aieb,bdjk,bgc,cfJKh,cgl,dlj,eiG,eGL,hKi",12,0x850000084012100004040410401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x53271bd1028,0x1d233,0x4d6d0935638,0x31443,0x39843,0x2da53,0x35e53,0x44a064,0x8cd274,0xa36484,0x9b2a94,0x75aac4,0xa5ded4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨8, [2, 6, 18, 20], 2⟩,
    .sector ⟨8, [6, 18, 20, 2], 2⟩,
    .sector ⟨12, [4, 10, 19, 21, 14], 2⟩,
    .sector ⟨12, [4, 10, 19, 21, 14], 3⟩,
    .sector ⟨12, [19, 21, 14, 4, 10], 1⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 7 0xa09690a4a094a043a06290629041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21697 : FaceCase 12 Order12.bounds tab12 where
  index := 21697
  code := ⟨"12 bcd,adef,afgh,aieb,bdjk,bgc,cfkl,cJi,dhL,eHlk,ejlg,gkjI",12,0x584001044008100404000410401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0xa651025,0x1d233,0x9ab5635,0x31443,0x74d278d9848,0x2da53,0x6de06449e58,0x52483,0x4ea93,0x5a8c3,0x56ed3,0x85e6e4,0x95a2f4,0x52d23,0x5eb33]⟩
  orientation := .signed 0x271b3000000276630000002d34b0000000000000000000000000000236630000000000013c6cc000000000000000000000000000000000000000000000000000000000000000000000000b308c000000000000000000000000000000000000000b24ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002678b00000000000000000000000000000000000000000000000000000000000000000000000066c230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,20,2⟩,⟨7,16,20,12,2⟩,⟨10,11,12,4,7⟩,⟨1,18,14,16,0⟩,⟨1,13,16,6,0⟩,⟨14,20,18,20,8⟩,⟨11,19,22,17,4⟩,⟨11,5,17,7,1⟩,⟨11,8,7,9,3⟩,⟨11,15,9,19,4⟩,⟨18,21,19,23,14⟩,⟨13,17,23,13,5⟩,⟨13,12,13,5,6⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨8,9,3,9,7⟩]
  cuts := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 18, 20], 3⟩,
    .sector ⟨8, [6, 18, 20, 2], 1⟩,
    .sector ⟨8, [6, 18, 20, 2], 2⟩,
    .sector ⟨12, [4, 10, 20, 22], 2⟩,
    .sector ⟨12, [4, 10, 20, 22], 3⟩,
    .sector ⟨12, [10, 20, 22, 4], 2⟩,
    .sector ⟨14, [4, 19, 16], 1⟩,
    .sector ⟨14, [4, 19, 16], 2⟩,
    .sector ⟨16, [6, 14, 23], 2⟩,
    .sector ⟨18, [15, 22, 20, 8], 2⟩,
    .sector ⟨22, [12, 20, 18, 17], 3⟩,
    .sector ⟨22, [20, 18, 17, 12], 2⟩,
    .sector ⟨22, [18, 17, 12, 20], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨20,8,18,22⟩,
    .fan ⟨22,12,20,18⟩]
  tree := .box (.close 14 0x321032a821a882a782b62153864032b584b3321064ba64b9b398b296)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21825 : FaceCase 12 Order12.bounds tab12 where
  index := 21825
  code := ⟨"12 bcd,adef,afgh,aieb,bdjk,blgc,cfKh,cgji,dhj,eihL,eLG,fJK",12,0xa01000084014100404040410401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0x55a6f6d1028,0x1d233,0x4d58e95d638,0x31443,0x39843,0x2da53,0x35e53,0x44a064,0x8cd274,0xa5e484,0x9daa94,0x656ca4,0xbd1ab4,0x424e3,0x4e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 18, 20], 2⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨14, [12, 18, 16, 4], 1⟩,
    .sector ⟨14, [12, 18, 16, 4], 2⟩,
    .sector ⟨20, [8, 23, 13], 2⟩]
  tree := .box (.close 3 0x916464919681)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21967 : FaceCase 12 Order12.bounds tab12 where
  index := 21967
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,bkc,cEl,cli,dhlj,dilK,eLJf,gKjih",12,0x954002014010040404000408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x434abac8c28,0x551024,0x3ce8a231238,0x4d5634,0x759844,0x6dde54,0x4a063,0x46673,0xa5da84,0x65aa94,0x42ce3,0x5e2f3,0x4ad03,0x5e713,0x56d23,0x5e933]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨20, [8, 23, 19, 10], 2⟩,
    .sector ⟨22, [12, 21, 18, 16, 14], 2⟩]
  tree := .box (.close 1 0x9640)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case21970 : FaceCase 12 Order12.bounds tab12 where
  index := 21970
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,bkc,cElh,cgi,dhlj,dilK,eLJf,gKji",12,0x944002014010040404040408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x434abac8c28,0x551024,0x3ce8a231238,0x4d5634,0x39843,0x35e53,0x4a063,0x46673,0xa5da84,0x65aa94,0x742cc4,0xbc5ed4,0x4ad03,0x5e713,0x56d23,0x5e933]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨20, [8, 23, 19, 10], 2⟩,
    .sector ⟨22, [12, 21, 18, 16], 2⟩]
  tree := .box (.close 1 0x9640)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
